/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.FullAge
import SkewExistenceAyb.SortForm.SortedConst

/-!
# The identities of `subsec:reverse-sort` for every class

For a sorted pair on a common template, without any restriction on the last ages: the two mixed
derivatives give the constant subdiagonals of every class off the selected slots, and, once all
static terms vanish, `eq:donor` for the class on the selected slot (`sorted_identities`).
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Domino
open SkewExistenceAyb.Grids SkewExistenceAyb.Induction

/-- The derivative of an inverse. -/
theorem D_inv (d : IntDeriv HField) {φ : HField⟦X⟧} (h0 : constantCoeff φ ≠ 0) :
    PhaseCoords.D d φ⁻¹ = -(φ⁻¹ * φ⁻¹ * PhaseCoords.D d φ) := by
  have e : φ * φ⁻¹ = 1 := PowerSeries.mul_inv_cancel _ h0
  have d1 : PhaseCoords.D d (1 : HField⟦X⟧) = 0 := by
    ext m
    rw [coeff_D, coeff_one, map_zero]
    split_ifs <;> simp
  have h := congrArg (PhaseCoords.D d) e
  rw [D_mul, d1] at h
  have : PhaseCoords.D d φ⁻¹ = φ⁻¹ * (φ * PhaseCoords.D d φ⁻¹) := by
    rw [← mul_assoc, mul_comm φ⁻¹ φ, e, one_mul]
  rw [this, eq_neg_of_add_eq_zero_left h]
  ring

/-- **The identities of the sort, for every class.**  In the layout of `sorted_lists_const`, with
the two lists of every class agreeing at the first age: `S` is the aligned ratio; on a class off
the selected slot which moves a bit, every supported subdiagonal of `M_S D_{wA} - D_{wB} M_S` is
constant; and on the class of the selected slot `eq:donor` holds once the static terms of the other
classes vanish. -/
theorem sorted_identities_on_horizons {A B D E F G : Diagram}
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (hF : IsConnectedSkew F)
    (hG : IsConnectedSkew G) (co : cellSchur A = cellSchur B)
    {N p r₁ r₂ e f w M : ℕ} (sA : span A = N) (sD : span D = N) (sE : span E = N)
    (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂) (r₁0 : 0 < r₁) (r₂0 : 0 < r₂)
    (end₁ : N % p ≠ r₁) (end₂ : N % p ≠ r₂)
    (paired : ∀ t, p * (t + e) + r₂ < N → p * t + r₁ < N)
    (mode : e = 0 ∨ ∀ t, p * t + r₁ < N → p * (t + e) + r₂ < N)
    (zeroA : ∀ k < N, k % p = r₁ → N ≤ partner p r₂ e k → bit A .Y k = 0)
    (zeroB : ∀ k < N, k % p = r₁ → N ≤ partner p r₂ e k → bit B .Y k = 0)
    (grid : ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hA hB) = 0)
    (DX : ∀ k ≤ N, bit D .X k = bit A .X k) (EX : ∀ k ≤ N, bit E .X k = bit B .X k)
    (DY : ∀ k ≤ N, bit D .Y k =
      if k < N ∧ k % p = r₁ then min (bit A .Y k) (bit A .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit A .Y ((k / p - e) * p + r₁)) (bit A .Y k)
      else bit A .Y k)
    (EY : ∀ k ≤ N, bit E .Y k =
      if k < N ∧ k % p = r₁ then min (bit B .Y k) (bit B .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit B .Y ((k / p - e) * p + r₁)) (bit B .Y k)
      else bit B .Y k)
    (evenp : Even p) (odd₁ : Odd r₁) (even₂ : Even r₂) (pf : p ∣ f) (hf : f ≠ 0) (hw : w < f)
    (hN : N = M * f + w) (M0 : 0 < M) (sF : span F = M) (sG : span G = M)
    (hco : cellSchur F = cellSchur G) {pY pX : Label × ℕ} (hpY : pY.2 ≤ w) (hpX : pX.2 ≤ w)
    (labY : pY.1 = .Y) (labX : pX.1 = .Y) (hne : pY ≠ pX) (evenY : Even pY.2)
    (evenX : Even pX.2) (evenw : Even w)
    (unselX : ∀ c ∈ classes p f r₁, (Label.Y, donorRes f p r₂ e c) ≠ pX)
    (portD : ∀ j ≤ M, bit D pY.1 (j * f + pY.2) = bit F .Y j ∧
      bit D pX.1 (j * f + pX.2) = bit F .X j)
    (portE : ∀ j ≤ M, bit E pY.1 (j * f + pY.2) = bit G .Y j ∧
      bit E pX.1 (j * f + pX.2) = bit G .X j)
    (off : ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * f + w, k % f = r → bit D l k = c ∧ bit E l k = c)
    {P' : Diagram} (hP : IsConnectedSkew P') (sP : span P' = f)
    (pre : ∀ k < f, wordX P' k = wordX (rotate E) k ∧ wordY P' k = wordY (rotate E) k)
    (first : ∀ c ∈ classes p f r₁,
      classList A N f p r₁ r₂ e c 0 = classList B N f p r₁ r₂ e c 0) :
    ∃ S : HField⟦X⟧, cellSchur D = cellSchur E ∧
      (∀ k ≤ N, uA hE k = coeff k (expand f hf S * mk (uA hD))) ∧
      (∀ c ∈ classes p f r₁, (Label.Y, donorRes f p r₂ e c) ≠ pY →
        (∃ j ≤ lastAge N f p r₂ e c,
          classList A N f p r₁ r₂ e c j ≠ 0 ∨ classList B N f p r₁ r₂ e c j ≠ 0) →
        ∀ s, coeff s S ≠ 0 → ∀ a, a + 1 + s ≤ lastAge N f p r₂ e c →
          classList A N f p r₁ r₂ e c (a + 1) - classList B N f p r₁ r₂ e c (a + 1 + s)
            = classList A N f p r₁ r₂ e c a - classList B N f p r₁ r₂ e c (a + s)) ∧
      ∀ c ∈ classes p f r₁, (Label.Y, donorRes f p r₂ e c) = pY →
        (∀ c' ∈ classes p f r₁, (Label.Y, donorRes f p r₂ e c') ≠ pY →
          ∀ m ≤ lastAge N f p r₂ e c', coeff m (sortOp S (classList A N f p r₁ r₂ e c')
            (classList B N f p r₁ r₂ e c')
            (phase f (mk (uA hD)) (donorRes f p r₂ e c'))) = 0) →
        ∀ m ≤ lastAge N f p r₂ e c, coeff m (sortOp S (classList A N f p r₁ r₂ e c)
          (classList B N f p r₁ r₂ e c)
          (phase f (mk (uA hD)) (donorRes f p r₂ e c))) = 0 := by
  classical
  have p0 : 0 < p := by omega
  have f0 : 0 < f := Nat.pos_of_ne_zero hf
  have fM : f ≤ M * f := Nat.le_mul_of_pos_left f M0
  have evenf : Even f := by
    obtain ⟨m, hm⟩ := pf
    rw [hm]
    exact evenp.mul_right m
  obtain ⟨cDE, pairing⟩ := inverse_sort_on_horizons hA hB hD hE co sA sD sE r₁p r₂p ne r₁0 r₂0
    end₁ end₂ paired zeroB grid DX EX DY EY
  have fits (C : Diagram) (zero : ∀ k < N, k % p = r₁ → N ≤ partner p r₂ e k →
      bit C .Y k = 0) : ∀ k < N, moved C p r₁ r₂ e k → partner p r₂ e k < N := by
    intro k hk hm
    by_contra! miss
    exact zero_ne_one ((zero k hk hm.1 miss).symm.trans hm.2.1)
  have sD' : span D = M * f + w := sD.trans hN
  have sE' : span E = M * f + w := sE.trans hN
  have pY2 : pY.2 < f := by omega
  have pX2 : pX.2 < f := by omega
  have cls : ∀ c ∈ classes p f r₁, c < f ∧ c % p = r₁ := fun c hc => by
    rwa [classes, mem_filter, mem_range] at hc
  set d : ℕ → ℕ := donorRes f p r₂ e with hd
  set v : ℕ → ℕ := turnedRes N f with hv
  set h : ℕ → ℕ := lastAge N f p r₂ e with hh
  let L (c : ℕ) := min (h c) (actualDonorAge N f p r₂ e c)
  have dlt : ∀ c, d c < f := fun c => Nat.mod_lt _ f0
  have vlt : ∀ c, v c < f := fun c => Nat.mod_lt _ f0
  have dp : ∀ c, d c % p = r₂ := fun c => by
    change partner p r₂ e c % f % p = r₂
    rw [Nat.mod_mod_of_dvd _ pf, partner, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt r₂p]
  have dinj : ∀ c ∈ classes p f r₁, ∀ c' ∈ classes p f r₁, d c = d c' → c = c' := by
    intro c hc c' hc' h
    have J : ∀ x ∈ classes p f r₁, partner p r₂ e x + r₁ = x + (e * p + r₂) := fun x hx => by
      have h1 := Nat.div_add_mod' x p
      rw [(cls x hx).2] at h1
      rw [partner, add_mul]
      omega
    have m1 : partner p r₂ e c ≡ partner p r₂ e c' [MOD f] := h
    have m2 := m1.add_right r₁
    rw [J c hc, J c' hc'] at m2
    have m3 := Nat.ModEq.add_right_cancel' _ m2
    have := Nat.mod_eq_of_lt (cls c hc).1
    have := Nat.mod_eq_of_lt (cls c' hc').1
    unfold Nat.ModEq at m3
    omega
  have hBound : ∀ c ∈ classes p f r₁, h c ≤ M :=
    fun c hc => (pairing_lastAge_bounds r₂p end₁ pf hf hw hN M0 mode hc).2
  have physical : ∀ c ∈ classes p f r₁, ∀ j, j * f + d c < N ↔
      j ≤ actualDonorAge N f p r₂ e c := by
    intro c hc j
    have dp' := dp c
    have df := dlt c
    change j * f + d c < N ↔ j ≤ (N - d c) / f
    rw [Nat.le_div_iff_mul_le f0]
    refine ⟨fun hj => by omega, fun hj => lt_of_le_of_ne (by omega) ?_⟩
    intro eq
    apply end₂
    rw [← eq, ← Nat.mod_mod_of_dvd _ pf, Nat.mul_add_mod', Nat.mod_eq_of_lt df, dp']
  have donorIn : ∀ c ∈ classes p f r₁, L c * f + d c < N ∧ L c ≤ M ∧ M ≤ L c + 1 := by
    intro c hc
    have df := dlt c
    have minus (x : ℕ) (xf : x < f) : M - 1 ≤ (N - x) / f := by
      refine (Nat.le_div_iff_mul_le f0).2 ?_
      rw [Nat.sub_mul, one_mul]
      omega
    have low : M - 1 ≤ L c := le_min
      (pairing_lastAge_bounds r₂p end₁ pf hf hw hN M0 mode hc).1 (minus (d c) df)
    exact ⟨(physical c hc _).2 (min_le_right _ _), (min_le_left _ _).trans (hBound c hc), by omega⟩
  have leOne : ∀ c ∈ classes p f r₁, h c ≤ L c + 1 :=
    fun c hc => (hBound c hc).trans (donorIn c hc).2.2
  have noLast : ∀ c ∈ classes p f r₁, L c < h c →
      classList A N f p r₁ r₂ e c (h c) = 0 ∧ classList B N f p r₁ r₂ e c (h c) = 0 := by
    intro c hc ht
    have miss : N ≤ h c * f + d c := by
      by_contra! fit
      have le := (physical c hc _).1 fit
      exact (not_lt_of_ge (le_min le_rfl le)) ht
    exact ⟨classList_eq_zero_of_missing_donor p0 pf (fits A zeroA) miss,
      classList_eq_zero_of_missing_donor p0 pf (fits B zeroB) miss⟩
  have head : signal hD pY.1 pY.2 ≠ 0 := by
    refine signal_ne_zero_of_bit hD (by omega) ?_
    have h1 := (portD 0 (Nat.zero_le _)).1
    rw [zero_mul, zero_add] at h1
    rw [h1]
    exact bit_zero F .Y
  have selPos : ∀ n ≤ M, n * f + pY.2 ≤ span D := fun n hn => by
    have := Nat.mul_le_mul_right f hn
    omega
  have hE' := isConnectedSkew_rotate hE
  obtain ⟨S, Q, rel, Q0, Qs, dSQ⟩ := exists_selected_data hD hE hF hG cDE hf hw sD' sE' sF sG hco
    hpY hpX hne portD portE off
  obtain ⟨Seat⟩ := nonempty_seats hP
  obtain ⟨Φ, Φcong, Φval, Φret⟩ := exists_opposed_phases hD pY2 head M0 hP sP Seat hE'
    (by rw [span_rotate, sE]; omega) pre
    (by
      have rX : ∀ k ≤ N, wordX (rotate E) k = bit E .Y (N - k) := fun k hk => by
        have h : bit (rotate E) .X k = 1 - bit E .Y (N - k) := by
          rw [bit_rotate hE (by omega), sE]
          rfl
        change 1 - wordX (rotate E) k = 1 - bit E .Y (N - k) at h
        omega
      have sR : span (rotate E) = N := span_rotate.trans sE
      intro j hj hx a ha
      rw [sR] at ha
      have jN : j ≤ N := by omega
      rw [rX _ ha.le]
      rw [rX _ jN] at hx
      set r := (N - j) % f with hr
      have rf : r < f := Nat.mod_lt _ f0
      by_cases sel : (Label.Y, r) ≠ pY ∧ (Label.Y, r) ≠ pX
      · obtain ⟨c', hc'⟩ := off .Y r rf sel.1 sel.2
        have res : (N - (a * f + j)) % f = r := by
          rw [hr, show N - j = N - (a * f + j) + a * f by omega, Nat.add_mul_mod_self_right]
        rw [(hc' _ (by omega) res).2]
        rwa [(hc' _ (by omega) hr.symm).2] at hx
      exfalso
      have q : ∀ s : Label × ℕ, (Label.Y, r) = s → s.2 ≤ w → N - j = M * f + s.2 := by
        intro s es sw
        have er : r = s.2 := (Prod.ext_iff.1 es).2
        have dd := Nat.div_add_mod' (N - j) f
        rw [← hr, er] at dd
        have : (N - j) / f = M := by
          rcases lt_trichotomy ((N - j) / f) M with h | h | h
          · have := Nat.mul_le_mul_right f (show (N - j) / f + 1 ≤ M by omega)
            rw [add_mul, one_mul] at this
            omega
          · exact h
          · have := Nat.mul_le_mul_right f (show M + 1 ≤ (N - j) / f by omega)
            rw [add_mul, one_mul] at this
            omega
        rw [this] at dd
        omega
      have : (Label.Y, r) = pY ∨ (Label.Y, r) = pX := by
        by_contra n
        exact sel ⟨fun h => n (.inl h), fun h => n (.inr h)⟩
      rcases this with es | es
      · have h1 := (portE M le_rfl).1
        have z : bit G .Y M = 0 := by rw [← sG]; exact bit_span hG .Y
        rw [labY, z] at h1
        rw [q pY es hpY, h1] at hx
        exact zero_ne_one hx
      · have h1 := (portE M le_rfl).2
        have z : bit G .X M = 0 := by rw [← sG]; exact bit_span hG .X
        rw [labX, z] at h1
        rw [q pX es hpX, h1] at hx
        exact zero_ne_one hx)
    (by
      have rY : ∀ k ≤ N, wordY (rotate E) k = 1 - bit E .X (N - k) := fun k hk => by
        have h : bit (rotate E) .Y k = 1 - bit E .X (N - k) := by
          rw [bit_rotate hE (by omega), sE]
          rfl
        exact h
      have sR : span (rotate E) = N := span_rotate.trans sE
      intro s hs hy a ha
      rw [sR] at ha
      have sN : s ≤ N := by omega
      rw [rY _ ha]
      rw [rY _ sN] at hy
      set r := (N - s) % f with hr
      have rf : r < f := Nat.mod_lt _ f0
      have n : ∀ t : Label × ℕ, t.1 = .Y → (Label.X, r) ≠ t := fun t ht c => by
        have := (Prod.ext_iff.1 c).1
        rw [ht] at this
        exact Label.noConfusion this
      obtain ⟨c', hc'⟩ := off .X r rf (n pY labY) (n pX labX)
      have res : (N - (a * f + s)) % f = r := by
        rw [hr, show N - s = N - (a * f + s) + a * f by omega, Nat.add_mul_mod_self_right]
      rw [(hc' _ (by omega) res).2]
      rwa [(hc' _ (by omega) hr.symm).2] at hy)
  -- the opposed coordinates, normalized at the reflection of `pX`
  set u0 : Fin f := ⟨w - pX.2, by omega⟩ with hu0
  have evenu : Even (w - pX.2) := (Nat.even_sub hpX).2 (iff_of_true evenw evenX)
  have headX : signal hE' .X (w - pX.2) ≠ 0 := by
    refine signal_ne_zero_of_bit hE' (by rw [span_rotate, sE]; omega) ?_
    have h2 := (portE M le_rfl).2
    have z : bit E Label.Y (M * f + pX.2) = 0 := by
      rw [labX] at h2
      rw [h2, ← sG]
      exact bit_span hG .X
    have e : M * f + w - (w - pX.2) = M * f + pX.2 := by omega
    rw [bit_rotate hE (by rw [sE]; omega), sE, show N - (w - pX.2) = M * f + pX.2 by omega]
    change 1 - bit E Label.Y (M * f + pX.2) = 1
    rw [z, sub_zero]
  have V0 : signal hE' .X (w - pX.2) = vA hP u0 := by
    have h1 := X_pow_dvd_iff.1 (Φcong u0) 0 M0
    rw [map_sub, sub_eq_zero, coeff_phase, coeff_mk, zero_mul, zero_add,
      coeff_zero_eq_constantCoeff_apply, map_mul, Φval, ← coeff_zero_eq_constantCoeff_apply,
      coeff_phase, coeff_mk, zero_mul, zero_add, Fin.val_mk, uA_zero, mul_one] at h1
    exact h1
  have nu : vA hP u0 ≠ 0 := V0 ▸ headX
  set c0 := vA hP u0 with hc0
  have inv0 : constantCoeff (Φ u0) ≠ 0 := by
    rw [Φval]
    exact nu
  set Ψ : Fin f → HField⟦X⟧ := fun u => Φ u * (Φ u0)⁻¹ with hΨ
  have Qphase : (X : HField⟦X⟧) ^ M ∣ PowerSeries.C c0 * Q - phase f (mk (vA hE')) u0 := by
    refine X_pow_dvd_iff.2 fun j hj => ?_
    have s : pX.1.swap = .X := by rw [labX]; rfl
    rw [map_sub, sub_eq_zero, coeff_C_mul, Qs j hj, stream, coeff_mk, s, coeff_phase, coeff_mk]
    change vA hP u0 * (signal hE' .X (j * f + (w - pX.2)) / signal hE' .X (w - pX.2))
      = vA hE' (j * f + (w - pX.2))
    rw [V0, mul_div_cancel₀ _ nu]
    rfl
  have opposed : ∀ u : Fin f, (X : HField⟦X⟧) ^ M ∣
      PowerSeries.C c0 * Q * Ψ u - phase f (mk (vA hE')) u := fun u => by
    have e : PowerSeries.C c0 * Q * Ψ u - phase f (mk (vA hE')) u
        = (PowerSeries.C c0 * Q - phase f (mk (vA hE')) u0) * Ψ u
          + (phase f (mk (vA hE')) u0 - Φ u0 * phase f (mk (uA hE')) 0) * Ψ u
          - (phase f (mk (vA hE')) u - Φ u * phase f (mk (uA hE')) 0) := by
      have i : Φ u0 * (Φ u0)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ inv0
      simp only [hΨ]
      linear_combination (Φ u * phase f (mk (uA hE')) 0) * i
    rw [e]
    exact dvd_sub (dvd_add (Qphase.mul_right _) ((Φcong u0).mul_right _)) (Φcong u)
  -- the series of the donors
  set P := slotSeries hD f (M + 1) pY.1 pY.2 with hPdef
  set Fs : ℕ → HField⟦X⟧ := fun c => staticSlot hD f (L c + 1) pY.1 pY.2 .Y (d c) with hFs
  have slot : ∀ r, (X : HField⟦X⟧) ^ (M + 1) ∣
      slotSeries hD f (M + 1) .Y r - phase f (mk (uA hD)) r := by
    intro r
    rw [X_pow_dvd_iff]
    intro j hj
    rw [map_sub, slotSeries, coeff_mk, ite_eq_left hj, coeff_phase, coeff_mk, sub_eq_zero]
    rfl
  have donors : ∀ c ∈ classes p f r₁,
      (X : HField⟦X⟧) ^ (L c + 1) ∣ P * Fs c - phase f (mk (uA hD)) (d c) := by
    intro c hc
    have le : L c + 1 ≤ M + 1 := Nat.succ_le_succ (donorIn c hc).2.1
    have h1 := slot_mul_static hD (f := f) (M := L c + 1) (l := .Y) (r := d c)
      (l₁ := pY.1) (r₁ := pY.2) (Nat.succ_pos _) head
    have h2 : (X : HField⟦X⟧) ^ (L c + 1) ∣ P - slotSeries hD f (L c + 1) pY.1 pY.2 := by
      rw [X_pow_dvd_iff]
      intro j hj
      rw [map_sub, hPdef, slotSeries, slotSeries, coeff_mk, coeff_mk, ite_eq_left (by omega),
        ite_eq_left hj, sub_self]
    have h3 : (X : HField⟦X⟧) ^ (L c + 1) ∣
        slotSeries hD f (L c + 1) .Y (d c) - phase f (mk (uA hD)) (d c) := by
      rw [X_pow_dvd_iff]
      intro j hj
      rw [map_sub, slotSeries, coeff_mk, ite_eq_left hj, coeff_phase, coeff_mk, sub_eq_zero]
      rfl
    have e : P * Fs c - phase f (mk (uA hD)) (d c)
        = (P - slotSeries hD f (L c + 1) pY.1 pY.2) * Fs c
          + (slotSeries hD f (L c + 1) pY.1 pY.2 * Fs c - slotSeries hD f (L c + 1) .Y (d c))
          + (slotSeries hD f (L c + 1) .Y (d c) - phase f (mk (uA hD)) (d c)) := by ring
    rw [e]
    exact dvd_add (dvd_add (h2.mul_right _) h1) h3
  -- the classes off the selected slot and the one on it
  set Γ := (classes p f r₁).filter (fun c => (Label.Y, d c) ≠ pY) with hΓ
  obtain ⟨cs, csum⟩ : ∃ cs : Option ℕ,
      ∀ c, c ∈ cs ↔ c ∈ classes p f r₁ ∧ (Label.Y, d c) = pY := by
    by_cases ex : ∃ c ∈ classes p f r₁, (Label.Y, d c) = pY
    · obtain ⟨c, hc, es⟩ := ex
      refine ⟨some c, fun c' => ⟨fun h' => ?_, fun h' => ?_⟩⟩
      · obtain rfl : c = c' := Option.mem_some_iff.1 h'
        exact ⟨hc, es⟩
      · exact Option.mem_some_iff.2 (dinj c hc c' h'.1 (Prod.ext_iff.1 (es.trans h'.2.symm)).2)
    · exact ⟨none, fun c => ⟨fun h' => (Option.not_mem_none _ h').elim,
        fun h' => (ex ⟨c, h'.1, h'.2⟩).elim⟩⟩
  set wA := classList A N f p r₁ r₂ e with hwA
  set wB := classList B N f p r₁ r₂ e with hwB
  have opCong : ∀ c ∈ classes p f r₁, ∀ (x y : HField⟦X⟧),
      (X : HField⟦X⟧) ^ (L c + 1) ∣ x - y → ∀ m ≤ h c,
      coeff m (sortOp S (wA c) (wB c) x) = coeff m (sortOp S (wA c) (wB c) y) := by
    intro c hc x y hxy m hm
    rw [coeff_sortOp, coeff_sortOp]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    by_cases hjL : j ≤ L c
    · have eq := X_pow_dvd_iff.mp hxy j (by omega)
      rw [map_sub, sub_eq_zero] at eq
      rw [eq]
    have le := leOne c hc
    have ej : j = h c := by omega
    have em : m = h c := by omega
    have z := noLast c hc (by omega)
    rw [ej, em, z.1, z.2, Int.cast_zero, sub_self, mul_zero, zero_mul, zero_mul]
  set wAs : ℕ → ℤ := cs.elim 0 wA with hwAs
  set wBs : ℕ → ℤ := cs.elim 0 wB with hwBs
  set hs : ℕ := cs.elim 0 h with hhs
  set vs : Fin f := ⟨v (cs.getD 0), vlt _⟩ with hvs
  have firsts : wAs 0 = wBs 0 := by
    rcases hcs : cs with _ | c
    · simp [hwAs, hwBs, hcs]
    · simp only [hwAs, hwBs, hcs, Option.elim_some]
      exact first c ((csum c).1 (by rw [hcs]; rfl)).1
  have hsM : hs ≤ M := by
    rcases hcs : cs with _ | c
    · simp [hhs, hcs]
    · simp only [hhs, hcs, Option.elim_some]
      exact hBound c ((csum c).1 (by rw [hcs]; rfl)).1
  have rel' : ∀ k ≤ N, uA hE k = coeff k (expand f hf S * mk (uA hD)) := fun k hk =>
    rel k (by omega)
  -- `eq:inverse-sort` on the static series
  have main := inverse_sort_operator_of_pairing hD hE sD p0 cDE pf (fM.trans (by omega)) hf S
    rel' (fits B zeroB) pairing
  have zero : inverseSum Γ S P Q Fs (fun c => Ψ ⟨v c, vlt c⟩) (Ψ vs) P wA wB h wAs wBs hs
      = 0 := by
    refine inverseSum_eq_zero_of_C_mul nu ?_
    have term : ∀ c ∈ classes p f r₁, ∀ x : HField⟦X⟧, ∀ n, n = h c →
        (X : HField⟦X⟧) ^ (L c + 1) ∣ x - phase f (mk (uA hD)) (d c) →
        coeff n (PowerSeries.C c0 * Q * Ψ ⟨v c, vlt c⟩ * sortOp S (wA c) (wB c) x)
          = coeff n (phase f (mk (vA hE')) (v c)
            * sortOp S (wA c) (wB c) (phase f (mk (uA hD)) (d c))) := by
      intro c hc x n hn hx
      have nM : n ≤ M := hn ▸ hBound c hc
      rw [coeff_mul_of_dvd_sub nM (coeff_zero_sortOp _ _ (first c hc)) (opposed _), mul_comm,
        mul_comm (phase f (mk (vA hE')) (v c))]
      have : ∀ j ≤ n, coeff j (sortOp S (wA c) (wB c) x)
          = coeff j (sortOp S (wA c) (wB c) (phase f (mk (uA hD)) (d c))) :=
        fun j hj => opCong c hc _ _ hx j (hn ▸ hj)
      rw [coeff_mul, coeff_mul]
      refine sum_congr rfl fun q hq => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hq
      rw [this q.1 (by omega)]
    rw [inverseSum]
    refine Eq.trans ?_ main
    rw [← sum_filter_add_sum_filter_not (classes p f r₁) (fun c => (Label.Y, d c) ≠ pY)]
    refine congrArg₂ (· + ·) (sum_congr rfl fun c hc => ?_) ?_
    · exact term c (mem_filter.1 hc).1 _ _ rfl (donors c (mem_filter.1 hc).1)
    have rest : (classes p f r₁).filter (fun c => ¬(Label.Y, d c) ≠ pY) = cs.toFinset := by
      ext c
      rw [mem_filter, Option.mem_toFinset, csum, not_not]
    rw [rest]
    rcases hcs : cs with _ | c
    · have z : ∀ x : HField⟦X⟧, sortOp S 0 0 x = 0 := fun x => by
        ext n
        rw [coeff_sortOp]
        simp
      simp [hwAs, hwBs, hcs, z]
    · have hc := (csum c).1 (by rw [hcs]; rfl)
      have l : pY.1 = .Y := labY
      have r : pY.2 = d c := by rw [← hc.2]
      have ev : vs = ⟨v c, vlt c⟩ := by
        simp only [hvs, hcs, Option.getD_some]
      have x : (X : HField⟦X⟧) ^ (L c + 1) ∣ P - phase f (mk (uA hD)) (d c) := by
        rw [hPdef, l, r]
        exact (pow_dvd_pow X (Nat.succ_le_succ (donorIn c hc.1).2.1)).trans (slot _)
      rw [Option.toFinset_some, sum_singleton, ev]
      simp only [hwAs, hwBs, hhs, hcs, Option.elim_some]
      exact term c hc.1 _ _ rfl x
  -- a class which moves a bit: the donor is occupied and the receiver residue empty
  have data : ∀ c ∈ classes p f r₁, (∃ j ≤ h c, wA c j ≠ 0 ∨ wB c j ≠ 0) →
      vA hP (v c) ≠ 0 ∧ Odd (v c) ∧
        ((Label.Y, d c) ≠ pY → ∀ n ≤ L c, IsCoord D .Y (n * f + d c)) := by
    intro c hc ⟨j, _, moves⟩
    obtain ⟨cf, cp⟩ := cls c hc
    obtain ⟨k, kN, kc, mv⟩ : ∃ k < N, k % f = c ∧
        (moved A p r₁ r₂ e k ∨ moved B p r₁ r₂ e k) := by
      have res : ∀ a, (a * f + c) % f = c := fun a => by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt cf]
      rcases moves with m | m
      · rw [hwA, classList] at m
        split_ifs at m with t
        · exact ⟨_, t.2.1, res _, .inl t.2.2⟩
        · exact absurd rfl m
      · rw [hwB, classList] at m
        split_ifs at m with t
        · exact ⟨_, t.2.1, res _, .inr t.2.2⟩
        · exact absurd rfl m
    have kdec : k / f * f + c = k := kc ▸ Nat.div_add_mod' k f
    have Jd : partner p r₂ e k % f = d c := by
      rw [← kdec, partner_add p0 pf, Nat.add_comm, Nat.add_mul_mod_self_right]
      rfl
    have sorted : ∀ (C C' : Diagram), (∀ k < N, moved C p r₁ r₂ e k → partner p r₂ e k < N) →
        moved C p r₁ r₂ e k →
        (∀ k ≤ N, bit C' .Y k =
          if k < N ∧ k % p = r₁ then min (bit C .Y k) (bit C .Y ((k / p + e) * p + r₂))
          else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
            max (bit C .Y ((k / p - e) * p + r₁)) (bit C .Y k)
          else bit C .Y k) →
        partner p r₂ e k < N ∧ bit C' .Y (partner p r₂ e k) = 1 ∧ bit C' .Y k = 0 := by
      intro C C' fit m C'Y
      have hr := m.1
      have Jlt := fit k kN m
      have Jp : partner p r₂ e k % p = r₂ := by
        rw [partner, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₂p]
      have Jq : partner p r₂ e k / p = k / p + e := by
        rw [partner, Nat.add_comm, Nat.add_mul_div_right _ _ p0, Nat.div_eq_of_lt r₂p,
          Nat.zero_add]
      have back : (partner p r₂ e k / p - e) * p + r₁ = k := by
        rw [Jq, Nat.add_sub_cancel, ← hr, Nat.div_add_mod']
      have Jz : bit C .Y (partner p r₂ e k) = 0 := m.2.2
      refine ⟨Jlt, ?_, ?_⟩
      · rw [C'Y _ Jlt.le, ite_eq_right fun h => ne (h.2.symm.trans Jp),
          ite_eq_left ⟨Jlt, Jp, by rw [Jq]; exact Nat.le_add_left _ _⟩, back, m.2.1, Jz]
        rfl
      · rw [C'Y k kN.le, ite_eq_left ⟨kN, hr⟩, m.2.1]
        change min 1 (bit C .Y (partner p r₂ e k)) = 0
        rw [Jz]
        rfl
    have both : partner p r₂ e k < N ∧
        ((bit D .Y (partner p r₂ e k) = 1 ∧ bit D .Y k = 0) ∨
          (bit E .Y (partner p r₂ e k) = 1 ∧ bit E .Y k = 0)) := by
      rcases mv with m | m
      · obtain ⟨Jlt, h1, h0⟩ := sorted A D (fits A zeroA) m DY
        exact ⟨Jlt, .inl ⟨h1, h0⟩⟩
      · obtain ⟨Jlt, h1, h0⟩ := sorted B E (fits B zeroB) m EY
        exact ⟨Jlt, .inr ⟨h1, h0⟩⟩
    have oc : Odd c := by
      have h1 := Nat.div_add_mod' c p
      rw [cp] at h1
      rw [← h1]
      exact (evenp.mul_left _).add_odd odd₁
    have n1 : (Label.Y, c) ≠ pY := fun h =>
      Nat.not_even_iff_odd.2 oc (by rw [show c = pY.2 from (Prod.ext_iff.1 h).2]; exact evenY)
    have n2 : (Label.Y, c) ≠ pX := fun h =>
      Nat.not_even_iff_odd.2 oc (by rw [show c = pX.2 from (Prod.ext_iff.1 h).2]; exact evenX)
    obtain ⟨cc, hcc⟩ := off .Y c cf n1 n2
    have cc0 : cc = 0 := by
      rcases both.2 with b | b
      · rw [← b.2, (hcc k (by omega) kc).1]
      · rw [← b.2, (hcc k (by omega) kc).2]
    have cN : c ≤ N := by omega
    have Nv : (N - c) / f * f + v c = N - c := Nat.div_add_mod' _ _
    refine ⟨?_, ?_, fun unsel n hn => ?_⟩
    · refine signal_ne_zero_of_bit hP (l := .X) (k := v c) (by have := vlt c; omega) ?_
      have res : (N - v c) % f = c := by
        rw [show N - v c = c + (N - c) / f * f by omega, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt cf]
      have vN : v c ≤ N := by have := vlt c; omega
      have r : bit (rotate E) .X (v c) = 1 - bit E .Y (N - v c) := by
        rw [bit_rotate hE (by omega), sE]
        rfl
      have z : bit E .Y (N - v c) = 0 := by
        rw [(hcc _ (by omega) res).2, cc0]
      rw [z, sub_zero] at r
      change 1 - wordX P' (v c) = 1
      rw [(pre _ (vlt c)).1]
      exact r
    · have : Even (M * f) := evenf.mul_left M
      have en : Even N := hN ▸ this.add evenw
      have od : Odd (N - c) := Nat.Even.sub_odd cN en oc
      change Odd ((N - c) % f)
      rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ (even_iff_two_dvd.1 evenf), ← Nat.odd_iff]
      exact od
    · obtain ⟨cd, hcd⟩ := off .Y _ (dlt c) unsel (unselX c hc)
      have cd1 : cd = 1 := by
        rcases both.2 with b | b
        · rw [← b.1, (hcd _ (by omega) Jd).1]
        · rw [← b.1, (hcd _ (by omega) Jd).2]
      have lt : n * f + d c < N := by
        have := Nat.mul_le_mul_right f hn
        have := (donorIn c hc).1
        omega
      refine ⟨?_, sD.symm ▸ lt, ?_⟩
      · have : 0 < d c := Nat.pos_of_ne_zero fun z => by
          have := dp c
          rw [z, Nat.zero_mod] at this
          omega
        omega
      · rw [(hcd _ (by omega) (by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (dlt c)])).1, cd1]
  -- the direction of the opposed argument, and the derivatives it gives
  have argument : ∀ c ∈ classes p f r₁, (∃ j ≤ h c, wA c j ≠ 0 ∨ wB c j ≠ 0) →
      ∃ (l : Label) (r : ℕ), r < f ∧ Odd r ∧ (∀ n < M, IsCoord D l (n * f + r)) ∧
        ∃ Ψj : Fin f → HField⟦X⟧,
          (∀ u, Retimed M (staticDir hD f M pY.1 pY.2 l r) (Ψ u) (Ψj u)) ∧
          constantCoeff (Ψj ⟨v c, vlt c⟩) ≠ 0 := by
    intro c hc moves
    obtain ⟨nz, odd, -⟩ := data c hc moves
    have fD : f ≤ span D := by omega
    obtain ⟨l, r, rf, rodd, coord, deriv⟩ := exists_odd_ratio_coordinate hD hP sP fD (vlt c)
      u0.isLt odd evenu nz nu
    have fixed : ∃ cst : ℤ, ∀ k ≤ N, k % f = r → bit D l k = cst := by
      have n1 : (l, r) ≠ pY := fun h => Nat.not_even_iff_odd.2 rodd
        (by rw [show r = pY.2 from (Prod.ext_iff.1 h).2]; exact evenY)
      have n2 : (l, r) ≠ pX := fun h => Nat.not_even_iff_odd.2 rodd
        (by rw [show r = pX.2 from (Prod.ext_iff.1 h).2]; exact evenX)
      obtain ⟨cst, hcst⟩ := off l r rf n1 n2
      exact ⟨cst, fun k hk e => (hcst k (by omega) e).1⟩
    have lt : ∀ n < M, n * f + r < N := by
      intro n hn
      have := Nat.mul_le_mul_right f (show n + 1 ≤ M by omega)
      rw [add_mul, one_mul] at this
      omega
    have coords : ∀ n < M, IsCoord D l (n * f + r) := by
      intro n hn
      obtain ⟨cst, hcst⟩ := fixed
      have r0 := coord.1
      refine ⟨by omega, sD.symm ▸ lt n hn, ?_⟩
      have h1 := hcst r (by have := coord.2.1; omega) (Nat.mod_eq_of_lt rf)
      rw [coord.2.2] at h1
      rw [hcst _ (lt n hn).le (by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt rf]), ← h1]
    have nej : (l, r) ≠ (pY.1, pY.2) := fun h => Nat.not_even_iff_odd.2 rodd
      (by rw [show r = pY.2 from (Prod.ext_iff.1 h).2]; exact evenY)
    set δj := staticDir hD f M pY.1 pY.2 l r with hδj
    obtain ⟨Φj, hΦj⟩ := Φret δj fun l' r' r'f => ⟨if (l', r') = (l, r) then 1 else 0,
      fun a ha => by
        rw [hδj, staticDir_staticSlot hD coords pY2 nej head rf
          (fun n hn => selPos n (by omega)) l' r'f
          (fun n hn => .inl (by
            have := Nat.mul_le_mul_right f (show n + 1 ≤ M by omega)
            rw [add_mul, one_mul] at this
            omega)) (fun _ => le_rfl) ha]
        simp only [ha, and_true]
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]⟩
    have Ψr : ∀ u, ∃ ψ, Retimed M δj (Ψ u) ψ := fun u =>
      ⟨_, (hΦj u).mul (retimed_inv (hΦj u0) inv0)⟩
    choose Ψj hΨj using Ψr
    refine ⟨l, r, rf, rodd, coords, Ψj, hΨj, ?_⟩
    have zv : constantCoeff (Ψ ⟨v c, vlt c⟩) = vA hP (v c) / vA hP u0 := by
      rw [hΨ, map_mul, constantCoeff_inv, Φval, Φval, div_eq_mul_inv]
    have h1 := congrArg (coeff 0) (hΨj ⟨v c, vlt c⟩ 0 M0)
    rw [coeff_D, coeff_zero_eq_constantCoeff_apply, zv, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply] at h1
    rw [← h1, hδj, staticDir_zero_ratio hD (by omega) coord.1 rf pY2 nej (fun n hn => by
      exact (coords n hn).2.2) head M0 hP sP (vlt c) u0.isLt]
    exact mul_ne_zero head deriv
  -- a direction on an odd or an unselected slot kills the selected data
  have kill : ∀ (L : ℕ) (l : Label) (r : ℕ), (∀ n < L, IsCoord D l (n * f + r)) → r < f →
      (l, r) ≠ pY → (l, r) ≠ pX → ∀ a,
      (∀ i, staticDir hD f L pY.1 pY.2 l r a (coeff i S) = 0) ∧
      (∀ i, staticDir hD f L pY.1 pY.2 l r a (coeff i Q) = 0) ∧
      ∀ i, staticDir hD f L pY.1 pY.2 l r a (coeff i P) = 0 := by
    intro L l r coords rf n1 n2 a
    have sig : ∀ t : Label × ℕ, t = pY ∨ t = pX → ∀ n ≤ M,
        staticDir hD f L pY.1 pY.2 l r a (signal hD t.1 (n * f + t.2)) = 0 := by
      intro t ht n hn
      have tw : t.2 ≤ w := by rcases ht with rfl | rfl <;> assumption
      have pos : n * f + t.2 ≤ span D := by
        have := Nat.mul_le_mul_right f hn
        omega
      rw [staticDir_signal hD coords a t.1 (.inl pos)]
      refine sum_eq_zero fun c _ => ?_
      rw [ite_eq_right, mul_zero]
      rintro ⟨e1, e2⟩
      have h2 := congrArg (· % f) e2
      simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt (show t.2 < f by omega),
        Nat.mod_eq_of_lt rf] at h2
      have : t = (l, r) := Prod.ext e1 h2
      rcases ht with rfl | rfl
      exacts [n1 this.symm, n2 this.symm]
    obtain ⟨h1, h2⟩ := dSQ _ fun t ht n hn => sig t ht n hn.le
    refine ⟨h1, h2, fun i => ?_⟩
    rw [hPdef, slotSeries, coeff_mk]
    split_ifs with hi
    · exact sig pY (.inl rfl) i (by omega)
    · exact map_zero _
  -- the donor series are constants of the argument directions
  have still : ∀ (l : Label) (r : ℕ), r < f → Odd r → (∀ n < M, IsCoord D l (n * f + r)) →
      ∀ c ∈ classes p f r₁, ∀ a, PhaseCoords.D (staticDir hD f M pY.1 pY.2 l r a) (Fs c) = 0 := by
    intro l r rf rodd coords c hc a
    by_cases aM : a < M
    swap
    · ext n
      rw [coeff_D, staticDir_of_le hD (by omega), map_zero]
    have nej : (l, r) ≠ (pY.1, pY.2) := fun h => Nat.not_even_iff_odd.2 rodd
      (by rw [show r = pY.2 from (Prod.ext_iff.1 h).2]; exact evenY)
    have nd : (Label.Y, d c) ≠ (l, r) := fun h => by
      have dr : d c = r := (Prod.ext_iff.1 h).2
      have ev : Even (d c) := by
        have ep : Even (partner p r₂ e c) := (evenp.mul_left _).add even₂
        change Even (partner p r₂ e c % f)
        rw [Nat.even_iff, Nat.mod_mod_of_dvd _ (even_iff_two_dvd.1 evenf), ← Nat.even_iff]
        exact ep
      rw [dr] at ev
      exact Nat.not_even_iff_odd.2 rodd ev
    have le := (donorIn c hc).2.1
    rw [hFs]
    change PhaseCoords.D (staticDir hD f M pY.1 pY.2 l r a)
      (staticSlot hD f (L c + 1) pY.1 pY.2 .Y (d c)) = 0
    rw [staticDir_staticSlot hD coords pY2 nej head rf (fun n hn => selPos n (by omega)) .Y
      (dlt c) (fun _ _ => .inr rfl) (fun e => absurd e nd) aM, ite_eq_right fun h => nd h.1]
  have Q00 : constantCoeff Q ≠ 0 := by
    rw [Q0]
    exact one_ne_zero
  have P00 : constantCoeff P ≠ 0 := by
    rw [hPdef, ← coeff_zero_eq_constantCoeff_apply, slotSeries, coeff_mk,
      ite_eq_left (Nat.succ_pos M), zero_mul, zero_add]
    exact head
  refine ⟨S, cDE, rel', fun c hc unsel moves => ?_, fun c hc sel static => ?_⟩
  · obtain ⟨-, -, coordsd'⟩ := data c hc moves
    have coordsd := coordsd' unsel
    obtain ⟨l, r, rf, rodd, coords, Ψj, hΨj, Φ0⟩ := argument c hc moves
    have nX := unselX c hc
    have nsel : (Label.Y, d c) ≠ (pY.1, pY.2) := unsel
    have nej : (l, r) ≠ (pY.1, pY.2) := fun h => Nat.not_even_iff_odd.2 rodd
      (by rw [show r = pY.2 from (Prod.ext_iff.1 h).2]; exact evenY)
    have nejX : (l, r) ≠ pX := fun h => Nat.not_even_iff_odd.2 rodd
      (by rw [show r = pX.2 from (Prod.ext_iff.1 h).2]; exact evenX)
    obtain ⟨-, hcM, Mhc⟩ := donorIn c hc
    have coordsd1 : ∀ n < L c + 1, IsCoord D .Y (n * f + d c) := fun n hn =>
      coordsd n (by omega)
    set δd := staticDir hD f (L c + 1) pY.1 pY.2 .Y (d c) with hδd
    set δj := staticDir hD f M pY.1 pY.2 l r with hδj
    -- the donor series under its own directions
    have dslot : ∀ T, T ≤ M + 1 → ∀ l' : Label, ∀ r' < f,
        (∀ n < T, n * f + r' ≤ span D ∨ l' = .Y) → ((l', r') = (Label.Y, d c) → T ≤ L c + 1) →
        ∀ a < L c + 1, PhaseCoords.D (δd a) (staticSlot hD f T pY.1 pY.2 l' r')
          = if (l', r') = (Label.Y, d c) ∧ a < T then X ^ a else 0 := by
      intro T TM l' r' r'f inside le a ha
      exact staticDir_staticSlot hD coordsd1 pY2 nsel head (dlt c)
        (fun n hn => selPos n (by omega)) l' r'f inside le ha
    have below : ∀ (l' : Label) (r' : ℕ), r' < f → ∀ n < M, n * f + r' ≤ span D ∨ l' = .Y := by
      intro l' r' r'f n hn
      have := Nat.mul_le_mul_right f (show n + 1 ≤ M by omega)
      rw [add_mul, one_mul] at this
      exact .inl (by omega)
    obtain ⟨Φd, hΦd⟩ := Φret δd fun l' r' r'f => ⟨if (l', r') = (Label.Y, d c) then 1 else 0,
      fun a ha => by
        rw [dslot M (by omega) l' r' r'f (below l' r' r'f) (fun _ => Mhc) a (by omega)]
        simp only [ha, and_true]
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]⟩
    have Ψr : ∀ u, ∃ ψ, Retimed M δd (Ψ u) ψ := fun u =>
      ⟨_, (hΦd u).mul (retimed_inv (hΦd u0) inv0)⟩
    choose Ψd hΨd using Ψr
    -- at the age `M` the direction is invisible to the opposed coordinates below `T ^ M`
    have Φtop : M < L c + 1 → ∀ u, (X : HField⟦X⟧) ^ M ∣ PhaseCoords.D (δd M) (Φ u) := by
      intro Mc u
      have kills : ∀ l' r', r' < f →
          PhaseCoords.D (δd M) (staticSlot hD f M pY.1 pY.2 l' r') = 0 := by
        intro l' r' r'f
        rw [dslot M (by omega) l' r' r'f (below l' r' r'f) (fun _ => Mhc) M Mc,
          ite_eq_right (fun h => lt_irrefl M h.2)]
      rcases (show M = 1 ∨ 2 ≤ M by omega) with one | two
      · have sig : ∀ l', ∀ k < f, δd M (signal hD l' k) = 0 := by
          intro l' k hk
          rw [hδd, staticDir_signal hD coordsd1 M l' (.inl (by omega))]
          refine sum_eq_zero fun c' hc' => ?_
          rw [mem_Ico] at hc'
          rw [ite_eq_right, mul_zero]
          rintro ⟨-, e⟩
          have := Nat.mul_le_mul_right f (show 1 ≤ c' by omega)
          omega
        have low := deriv_hK_of_signals hD (δd M) (n := f) sig
        have z : δd M (vA hP u) = 0 := deriv_signal_of_hK hP sP _ low .X u.isLt
        rw [show (X : HField⟦X⟧) ^ M = X ^ 1 by rw [one], pow_one, X_dvd_iff,
          ← coeff_zero_eq_constantCoeff_apply, coeff_D, coeff_zero_eq_constantCoeff_apply,
          Φval, z]
      set δ' : ℕ → IntDeriv HField := fun a => if a = M - 1 then δd M else 0 with hδ'
      have zeroD : ∀ x : HField⟦X⟧, PhaseCoords.D (0 : IntDeriv HField) x = 0 := fun x => by
        ext n
        simp
      obtain ⟨ψ, hψ⟩ := Φret δ' fun l' r' r'f => ⟨0, fun a _ => by
        rw [mul_zero, hδ']
        change PhaseCoords.D (if a = M - 1 then δd M else 0) _ = 0
        split_ifs
        exacts [kills l' r' r'f, zeroD _]⟩
      have h0 := hψ u 0 M0
      have h1 := hψ u (M - 1) (by omega)
      simp only [hδ', ite_eq_right (show ¬0 = M - 1 by omega), zeroD, pow_zero, one_mul] at h0
      simp only [hδ', ↓reduceIte] at h1
      rw [h1, ← h0, mul_zero]
      exact dvd_zero _
    have dΨ : ∀ u, ∀ a ≤ L c, (X : HField⟦X⟧) ^ M ∣
        PhaseCoords.D (δd a) (Ψ u) - X ^ a * Ψd u := by
      intro u a ha
      by_cases aM : a < M
      · rw [hΨd u a aM, sub_self]
        exact dvd_zero _
      have e : a = M := by omega
      rw [e]
      refine dvd_sub ?_ (dvd_mul_right _ _)
      have t := Φtop (by omega)
      rw [hΨ]
      change (X : HField⟦X⟧) ^ M ∣ PhaseCoords.D (δd M) (Φ u * (Φ u0)⁻¹)
      rw [D_mul, D_inv _ inv0]
      exact dvd_add ((((t u0).mul_left _).neg_right).mul_left _) ((t u).mul_right _)
    have jzero : ∀ a, M ≤ a → ∀ x : HField⟦X⟧, PhaseCoords.D (δj a) x = 0 := fun a ha x => by
      ext n
      rw [coeff_D, hδj, staticDir_of_le hD ha, map_zero]
    have jΨ : ∀ u a, (X : HField⟦X⟧) ^ M ∣ PhaseCoords.D (δj a) (Ψ u) - X ^ a * Ψj u := by
      intro u a
      by_cases aM : a < M
      · rw [hΨj u a aM, sub_self]
        exact dvd_zero _
      rw [jzero a (by omega), zero_sub]
      exact ((pow_dvd_pow X (by omega : M ≤ a)).mul_right _).neg_right
    have comm : ∀ b x, δd 0 (δj b x) = δj b (δd 0 x) := by
      intro b x
      exact staticDir_comm_of_coords hD coordsd1 coords pY2 nsel nej (dlt c) rf
        (fun n hn => selPos n (by omega)) 0 b x
    have jΨ1 : ∀ u a, (X : HField⟦X⟧) ^ M ∣
        PhaseCoords.D (δj a) (Ψd u) - X ^ a * PhaseCoords.D (δd 0) (Ψj u) := by
      intro u a
      by_cases aM : a < M
      · rw [retimed_mixed M0 comm (hΨd u) (hΨj u) a aM, sub_self]
        exact dvd_zero _
      rw [jzero a (by omega), zero_sub]
      exact ((pow_dvd_pow X (by omega : M ≤ a)).mul_right _).neg_right
    have kd := kill (L c + 1) .Y (d c) coordsd1 (dlt c) unsel nX
    have kj := kill M l r coords rf nej nejX
    have dF : ∀ γ ∈ Γ, ∀ a ≤ L c, PhaseCoords.D (δd a) (Fs γ)
        = if γ = c then X ^ a else 0 := by
      intro γ hγ a ha
      have hγc := (mem_filter.1 hγ).1
      have le := (donorIn γ hγc).2.1
      have same_slot : (Label.Y, d γ) = (Label.Y, d c) ↔ γ = c :=
        ⟨fun h => dinj γ hγc c hc (Prod.ext_iff.1 h).2, fun h => by rw [h]⟩
      change PhaseCoords.D (δd a) (staticSlot hD f (L γ + 1) pY.1 pY.2 .Y (d γ)) = _
      rw [dslot (L γ + 1) (by omega) .Y (d γ) (dlt γ) (fun _ _ => .inr rfl)
        (fun e => by rw [same_slot.1 e]) a (by omega)]
      refine if_congr ?_ rfl rfl
      rw [same_slot]
      exact ⟨fun h => h.1, fun e => ⟨e, by rw [e]; omega⟩⟩
    have diag := constant_subdiagonals_mod_on_horizons (Γ := Γ) (b := S) (P := P) (Q := Q)
      (Φs := Ψ vs)
      (Ps := P) (Φs1 := Ψd vs) (Φs2 := PhaseCoords.D (δd 0) (Ψj vs)) (F := Fs)
      (Φ := fun γ => Ψ ⟨v γ, vlt γ⟩) (Φ1 := fun γ => Ψd ⟨v γ, vlt γ⟩)
      (Φj := fun γ => Ψj ⟨v γ, vlt γ⟩)
      (Φ2 := fun γ => PhaseCoords.D (δd 0) (Ψj ⟨v γ, vlt γ⟩)) (wA := wA) (wB := wB) (h := h)
      (wAs := wAs) (wBs := wBs) (hs := hs) (K := M) (γ₀ := c) (mem_filter.2 ⟨hc, unsel⟩)
      (δd := δd) (δj := δj) (L := L c) zero (fun γ hγ => hBound γ (mem_filter.1 hγ).1) hsM
      (fun γ hγ => first γ (mem_filter.1 hγ).1) firsts (leOne c hc)
      (fun ht => (noLast c hc ht).1.trans (noLast c hc ht).2.symm)
      (fun a _ i => (kd a).1 i) (fun a _ i => (kj a).1 i)
      (fun a _ i => (kd a).2.2 i) (fun a _ i => (kj a).2.2 i)
      (fun a _ i => (kd a).2.1 i) (fun a _ i => (kj a).2.1 i)
      (fun a _ i => (kd a).2.2 i) (fun a _ i => (kj a).2.2 i)
      dF (fun γ hγ a _ => still l r rf rodd coords γ (mem_filter.1 hγ).1 a)
      (fun γ _ a ha => dΨ _ a ha) (fun γ _ a _ => jΨ _ a) (fun γ _ a _ => jΨ1 _ a)
      (fun a ha => dΨ vs a ha) (fun a _ => jΨ1 vs a) P00 Q00 Φ0
    intro s bs a ha
    by_cases hL : a + 1 ≤ L c
    · exact diag s bs a ha hL
    have bound := leOne c hc
    have ah : a + 1 = h c := by omega
    have sz : s = 0 := by omega
    subst s
    have agree : ∀ j ≤ L c, wA c j = wB c j := by
      intro j
      induction j with
      | zero => exact fun _ => first c hc
      | succ j ih =>
        intro hj
        have step := diag 0 bs j (by omega) hj
        have low := ih (by omega)
        simp only [add_zero] at step
        omega
    have z := noLast c hc (by omega)
    rw [add_zero, add_zero, ah, z.1, z.2, agree a (by omega), sub_self, sub_self]
  · have le := hBound c hc
    have es : cs = some c := (Option.mem_def.1 ((csum c).2 ⟨hc, sel⟩))
    have eA : wAs = wA c := by rw [hwAs, es]; rfl
    have eB : wBs = wB c := by rw [hwBs, es]; rfl
    have eh : hs = h c := by rw [hhs, es]; rfl
    have ev : vs = ⟨v c, vlt c⟩ := by simp only [hvs, es, Option.getD_some]
    have x : (X : HField⟦X⟧) ^ (M + 1) ∣ P - phase f (mk (uA hD)) (d c) := by
      rw [hPdef, labY, show pY.2 = d c by rw [← sel]]
      exact slot _
    have cong : ∀ (x y : HField⟦X⟧) (uA' uB' : ℕ → ℤ) (n : ℕ),
        (X : HField⟦X⟧) ^ (n + 1) ∣ x - y → ∀ m ≤ n,
        coeff m (sortOp S uA' uB' x) = coeff m (sortOp S uA' uB' y) := by
      intro x y uA' uB' n hxy m hm
      rw [coeff_sortOp, coeff_sortOp]
      refine sum_congr rfl fun q hq => ?_
      rw [mem_range] at hq
      have := X_pow_dvd_iff.1 hxy q (by omega)
      rw [map_sub, sub_eq_zero] at this
      rw [this]
    intro m hm
    by_cases moves : ∃ j ≤ h c, wA c j ≠ 0 ∨ wB c j ≠ 0
    swap
    · have z : ∀ j ≤ h c, wA c j = 0 ∧ wB c j = 0 := fun j hj =>
        ⟨not_not.1 fun n => moves ⟨j, hj, .inl n⟩, not_not.1 fun n => moves ⟨j, hj, .inr n⟩⟩
      rw [coeff_sortOp]
      refine sum_eq_zero fun y hy => ?_
      rw [mem_range] at hy
      rw [(z y (by omega)).1, (z m hm).2, sub_self, mul_zero, zero_mul]
    obtain ⟨l, r, rf, rodd, coords, Ψj, hΨj, Φ0⟩ := argument c hc moves
    have nej : (l, r) ≠ pY := fun h => Nat.not_even_iff_odd.2 rodd
      (by rw [show r = pY.2 from (Prod.ext_iff.1 h).2]; exact evenY)
    have nejX : (l, r) ≠ pX := fun h => Nat.not_even_iff_odd.2 rodd
      (by rw [show r = pX.2 from (Prod.ext_iff.1 h).2]; exact evenX)
    have kj := kill M l r coords rf nej nejX
    have hsM' : hs ≤ M := hsM
    have donorEq := donor_mod (Γ := Γ) (b := S) (P := P) (Q := Q) (Φs := Ψ vs) (Ps := P)
      (Φsj := Ψj vs) (F := Fs) (Φ := fun γ => Ψ ⟨v γ, vlt γ⟩)
      (Φj := fun γ => Ψj ⟨v γ, vlt γ⟩) (wA := wA) (wB := wB) (h := h) (wAs := wAs)
      (wBs := wBs) (hs := hs) (K := M) (δj := staticDir hD f M pY.1 pY.2 l r) zero hsM'
      (fun a _ i => (kj a).1 i) (fun a _ i => (kj a).2.2 i) (fun a _ i => (kj a).2.1 i)
      (fun a _ i => (kj a).2.2 i)
      (fun γ hγ a _ => still l r rf rodd coords γ (mem_filter.1 hγ).1 a)
      (fun a ha => by
        rw [hΨj vs a (by omega), sub_self]
        exact dvd_zero _)
      (fun γ hγ n hn => by
        rw [opCong γ (mem_filter.1 hγ).1 _ _ (donors γ (mem_filter.1 hγ).1) n hn]
        exact static γ (mem_filter.1 hγ).1 (mem_filter.1 hγ).2 n hn)
      firsts Q00 (ev ▸ Φ0) m (eh ▸ hm)
    rw [eA, eB] at donorEq
    rw [← cong _ _ _ _ _ x m (le_trans hm le)]
    exact donorEq

/-- The sorted identities on fully paired horizons, with no restriction on the last age. -/
theorem sorted_identities {A B D E F G : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (hF : IsConnectedSkew F)
    (hG : IsConnectedSkew G) (co : cellSchur A = cellSchur B)
    {N p r₁ r₂ e f w M : ℕ} (sA : span A = N) (sD : span D = N) (sE : span E = N)
    (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂) (r₁0 : 0 < r₁) (r₂0 : 0 < r₂)
    (end₁ : N % p ≠ r₁) (end₂ : N % p ≠ r₂)
    (same : ∀ t, p * t + r₁ < N ↔ p * (t + e) + r₂ < N)
    (grid : ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hA hB) = 0)
    (DX : ∀ k ≤ N, bit D .X k = bit A .X k) (EX : ∀ k ≤ N, bit E .X k = bit B .X k)
    (DY : ∀ k ≤ N, bit D .Y k =
      if k < N ∧ k % p = r₁ then min (bit A .Y k) (bit A .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit A .Y ((k / p - e) * p + r₁)) (bit A .Y k)
      else bit A .Y k)
    (EY : ∀ k ≤ N, bit E .Y k =
      if k < N ∧ k % p = r₁ then min (bit B .Y k) (bit B .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit B .Y ((k / p - e) * p + r₁)) (bit B .Y k)
      else bit B .Y k)
    (evenp : Even p) (odd₁ : Odd r₁) (even₂ : Even r₂) (pf : p ∣ f) (hf : f ≠ 0) (hw : w < f)
    (hN : N = M * f + w) (M0 : 0 < M) (sF : span F = M) (sG : span G = M)
    (hco : cellSchur F = cellSchur G) {pY pX : Label × ℕ} (hpY : pY.2 ≤ w) (hpX : pX.2 ≤ w)
    (labY : pY.1 = .Y) (labX : pX.1 = .Y) (hne : pY ≠ pX) (evenY : Even pY.2)
    (evenX : Even pX.2) (evenw : Even w)
    (unselX : ∀ c ∈ classes p f r₁, (Label.Y, donorRes f p r₂ e c) ≠ pX)
    (portD : ∀ j ≤ M, bit D pY.1 (j * f + pY.2) = bit F .Y j ∧
      bit D pX.1 (j * f + pX.2) = bit F .X j)
    (portE : ∀ j ≤ M, bit E pY.1 (j * f + pY.2) = bit G .Y j ∧
      bit E pX.1 (j * f + pX.2) = bit G .X j)
    (off : ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * f + w, k % f = r → bit D l k = c ∧ bit E l k = c)
    {P' : Diagram} (hP : IsConnectedSkew P') (sP : span P' = f)
    (pre : ∀ k < f, wordX P' k = wordX (rotate E) k ∧ wordY P' k = wordY (rotate E) k)
    (first : ∀ c ∈ classes p f r₁,
      classList A N f p r₁ r₂ e c 0 = classList B N f p r₁ r₂ e c 0) :
    ∃ S : HField⟦X⟧, (∀ k ≤ N, uA hE k = coeff k (expand f hf S * mk (uA hD))) ∧
      (∀ c ∈ classes p f r₁, (Label.Y, donorRes f p r₂ e c) ≠ pY →
        (∃ j ≤ lastAge N f p r₂ e c,
          classList A N f p r₁ r₂ e c j ≠ 0 ∨ classList B N f p r₁ r₂ e c j ≠ 0) →
        ∀ s, coeff s S ≠ 0 → ∀ a, a + 1 + s ≤ lastAge N f p r₂ e c →
          classList A N f p r₁ r₂ e c (a + 1) - classList B N f p r₁ r₂ e c (a + 1 + s)
            = classList A N f p r₁ r₂ e c a - classList B N f p r₁ r₂ e c (a + s)) ∧
      ∀ c ∈ classes p f r₁, (Label.Y, donorRes f p r₂ e c) = pY →
        (∀ c' ∈ classes p f r₁, (Label.Y, donorRes f p r₂ e c') ≠ pY →
          ∀ m ≤ lastAge N f p r₂ e c', coeff m (sortOp S (classList A N f p r₁ r₂ e c')
            (classList B N f p r₁ r₂ e c')
            (phase f (mk (uA hD)) (donorRes f p r₂ e c'))) = 0) →
        ∀ m ≤ lastAge N f p r₂ e c, coeff m (sortOp S (classList A N f p r₁ r₂ e c)
          (classList B N f p r₁ r₂ e c)
          (phase f (mk (uA hD)) (donorRes f p r₂ e c))) = 0 := by
  have fit : ∀ k < N, k % p = r₁ → ¬N ≤ partner p r₂ e k := by
    intro k hk kr miss
    have bk : k / p * p + r₁ = k := kr ▸ Nat.div_add_mod' _ _
    have one := (same (k / p)).mp (by rwa [mul_comm, bk])
    exact (not_le_of_gt (show partner p r₂ e k < N by
      simpa only [partner, mul_comm p] using one)) miss
  obtain ⟨S, -, result⟩ := sorted_identities_on_horizons hA hB hD hE hF hG co sA sD sE r₁p r₂p
    ne r₁0 r₂0 end₁ end₂ (fun t => (same t).mpr) (.inr fun t => (same t).mp)
    (fun k hk hr miss => (fit k hk hr miss).elim) (fun k hk hr miss => (fit k hk hr miss).elim)
    grid DX EX DY EY evenp odd₁ even₂ pf hf hw hN M0 sF sG hco hpY hpX labY labX hne
    evenY evenX evenw unselX portD portE off hP sP pre first
  exact ⟨S, result⟩

end SkewExistenceAyb.PhaseCoords.SortForm
