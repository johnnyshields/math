/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.PhaseCoords.OpposedPorts
import SkewExistenceAyb.SortForm.InverseSort

/-!
# `eq:inverse-sort` split into donor classes

`subsec:reverse-sort`: "split the aligned age into residues modulo `e`".  In a chart of pitch `f`,
a multiple of `p`, the moved positions fall into the classes `c < f`, `c ≡ r₁ (mod p)`.  On each
class the partner sits at a fixed residue `d` and the turned position at a fixed residue `v`, and
the pairing is one coefficient, `eq:sort-operator`, at the last donor age `h`.

* `inverse_sort_classes`: the identity, indexed by donor age.
* `inverse_sort_operator`: the same in the form `eq:sort-operator`, on the true signals.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Domino
open SkewExistenceAyb.Grids SkewExistenceAyb.Induction

/-- The residues modulo `f` of the positions of the residue `r₁` modulo `p`. -/
def classes (p f r₁ : ℕ) : Finset ℕ := (range f).filter fun c => c % p = r₁

/-- The partner of the position `k`. -/
def partner (p r₂ e k : ℕ) : ℕ := (k / p + e) * p + r₂

/-- The donor age aligned with the last receiver of the class `c`.
It can be one beyond the short donor in the turned directed sort. -/
def lastAge (N f p r₂ e c : ℕ) : ℕ := (N - c) / f + partner p r₂ e c / f

/-- The donor residue of the class `c`. -/
def donorRes (f p r₂ e c : ℕ) : ℕ := partner p r₂ e c % f

/-- The age of the actual last donor in the phase of class `c`. -/
def actualDonorAge (N f p r₂ e c : ℕ) : ℕ := (N - donorRes f p r₂ e c) / f

/-- The residue of the turned position of the class `c`. -/
def turnedRes (N f c : ℕ) : ℕ := (N - c) % f

/-- The list of the class `c`, indexed by donor age. -/
def classList (A : Diagram) (N f p r₁ r₂ e c j : ℕ) : ℤ :=
  if partner p r₂ e c / f ≤ j ∧ (j - partner p r₂ e c / f) * f + c < N
      ∧ moved A p r₁ r₂ e ((j - partner p r₂ e c / f) * f + c) then 1 else 0

theorem partner_add {f p r₂ e : ℕ} (p0 : 0 < p) (pf : p ∣ f) (a c : ℕ) :
    partner p r₂ e (a * f + c) = a * f + partner p r₂ e c := by
  obtain ⟨m, rfl⟩ := pf
  have : (a * (p * m) + c) / p = a * m + c / p := by
    rw [show a * (p * m) + c = c + a * m * p by ring, Nat.add_mul_div_right _ _ p0, add_comm]
  rw [partner, partner, this]
  ring

/-- Equal-age partners of positions in the first refined period stay in that period. -/
theorem partner_lt_of_same_age {p f r₂ c : ℕ} (pf : p ∣ f) (r₂p : r₂ < p)
    (cf : c < f) : partner p r₂ 0 c < f := by
  obtain ⟨m, hm⟩ := pf
  have q : c / p < m := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt r₂p)).mpr
    (by rw [mul_comm, ← hm]; exact cf)
  have le := Nat.mul_le_mul_right p (show c / p + 1 ≤ m by omega)
  rw [add_mul, one_mul, mul_comm m, ← hm] at le
  simp only [partner, add_zero]
  omega

/-- The pairing coefficient is taken at age `M - 1` or `M`, even if the last paired donor
position is absent in the turned equal-age presentation. -/
theorem pairing_lastAge_bounds {N p r₁ r₂ e f w M c : ℕ}
    (r₂p : r₂ < p) (end₁ : N % p ≠ r₁) (pf : p ∣ f) (hf : f ≠ 0)
    (hw : w < f) (hN : N = M * f + w) (M0 : 0 < M)
    (mode : e = 0 ∨ ∀ t, p * t + r₁ < N → p * (t + e) + r₂ < N)
    (hc : c ∈ classes p f r₁) : M - 1 ≤ lastAge N f p r₂ e c ∧ lastAge N f p r₂ e c ≤ M := by
  have f0 := Nat.pos_of_ne_zero hf
  have p0 := Nat.zero_lt_of_lt r₂p
  rw [classes, mem_filter, mem_range] at hc
  obtain ⟨cf, cp⟩ := hc
  have fM := Nat.le_mul_of_pos_left f M0
  have le : M - 1 ≤ (N - c) / f := by
    refine (Nat.le_div_iff_mul_le f0).2 ?_
    rw [Nat.sub_mul, one_mul]
    omega
  refine ⟨le.trans (Nat.le_add_right _ _), ?_⟩
  rcases mode with rfl | same
  · rw [lastAge, Nat.div_eq_of_lt (partner_lt_of_same_age pf r₂p cf), add_zero]
    have hd := Nat.div_mul_le_self (N - c) f
    by_contra! too
    have big := Nat.mul_le_mul_right f (show M + 1 ≤ (N - c) / f by omega)
    rw [add_mul, one_mul] at big
    omega
  let k := (N - c) / f * f + c
  have kp : k % p = r₁ := by
    rw [← Nat.mod_mod_of_dvd _ pf, show k % f = c from by
      simp [k, Nat.mod_eq_of_lt cf], cp]
  have hk : k < N := by
    have hm := Nat.div_mul_le_self (N - c) f
    exact lt_of_le_of_ne (by dsimp [k]; omega) (fun eq => end₁ (eq ▸ kp))
  have Jlt : partner p r₂ e k < N := by
    have fit := same (k / p) (by rwa [mul_comm, ← kp, Nat.div_add_mod'])
    rwa [mul_comm] at fit
  rw [show k = (N - c) / f * f + c from rfl, partner_add p0 pf] at Jlt
  have Jbase : partner p r₂ e c / f * f + donorRes f p r₂ e c =
      partner p r₂ e c := Nat.div_add_mod' _ _
  rw [← Jbase, ← add_assoc, ← add_mul] at Jlt
  by_contra! too
  have big := Nat.mul_le_mul_right f (show M + 1 ≤ lastAge N f p r₂ e c by omega)
  rw [add_mul, one_mul] at big
  change lastAge N f p r₂ e c * f + donorRes f p r₂ e c < N at Jlt
  omega

/-- An indicator is zero when its donor lies past the horizon and unmatched receivers are zero. -/
theorem classList_eq_zero_of_missing_donor {A : Diagram} {N f p r₁ r₂ e c j : ℕ}
    (p0 : 0 < p) (pf : p ∣ f)
    (fit : ∀ k < N, moved A p r₁ r₂ e k → partner p r₂ e k < N)
    (miss : N ≤ j * f + donorRes f p r₂ e c) :
    classList A N f p r₁ r₂ e c j = 0 := by
  rw [classList, ite_eq_right]
  rintro ⟨hj, hk, hm⟩
  have lt := fit _ hk hm
  let τ := partner p r₂ e c / f
  have base : τ * f + donorRes f p r₂ e c = partner p r₂ e c := Nat.div_add_mod' _ _
  rw [partner_add p0 pf] at lt
  change (j - τ) * f + partner p r₂ e c < N at lt
  rw [← base, ← add_assoc, ← add_mul, Nat.sub_add_cancel (show τ ≤ j from hj)] at lt
  exact (not_le_of_gt lt) miss

/-- **`eq:inverse-sort`, class by class.** -/
theorem sum_moved_classes {A D : Diagram} (hD : IsConnectedSkew D) {N f p r₁ r₂ e : ℕ}
    (p0 : 0 < p) (pf : p ∣ f) (f0 : 0 < f) (fN : f ≤ N) (V : ℕ → HField) :
    (∑ k ∈ range N, if moved A p r₁ r₂ e k then uA hD (partner p r₂ e k) * V (N - k) else 0)
      = ∑ c ∈ classes p f r₁, ∑ j ∈ range (lastAge N f p r₂ e c + 1),
          (classList A N f p r₁ r₂ e c j : HField) * uA hD (j * f + donorRes f p r₂ e c)
            * V ((lastAge N f p r₂ e c - j) * f + turnedRes N f c) := by
  classical
  have modp : ∀ k, k % f % p = k % p := fun k => Nat.mod_mod_of_dvd k pf
  rw [← sum_filter]
  have maps : ∀ k ∈ (range N).filter (moved A p r₁ r₂ e), k % f ∈ classes p f r₁ := by
    intro k hk
    rw [mem_filter] at hk
    exact mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ f0), (modp k).trans hk.2.1⟩
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun c hc => ?_
  rw [classes, mem_filter, mem_range] at hc
  have cN : c ≤ N := by omega
  set τ := partner p r₂ e c / f with hτ
  set d := donorRes f p r₂ e c with hd
  set h := lastAge N f p r₂ e c with hh
  have hh' : h = (N - c) / f + τ := rfl
  have Jc : τ * f + d = partner p r₂ e c := Nat.div_add_mod' _ _
  have Nc : (N - c) / f * f + turnedRes N f c = N - c := Nat.div_add_mod' _ _
  have rhs : ∀ j ∈ range (h + 1),
      (classList A N f p r₁ r₂ e c j : HField) * uA hD (j * f + d)
          * V ((h - j) * f + turnedRes N f c)
        = if τ ≤ j ∧ (j - τ) * f + c < N ∧ moved A p r₁ r₂ e ((j - τ) * f + c) then
            uA hD (j * f + d) * V ((h - j) * f + turnedRes N f c) else 0 := by
    intro j _
    rw [classList, ← hτ]
    split_ifs
    · rw [Int.cast_one, one_mul]
    · rw [Int.cast_zero, zero_mul, zero_mul]
  rw [sum_congr rfl rhs, ← sum_filter]
  have split : ∀ k, k % f = c → k / f * f + c = k := fun k hk => hk ▸ Nat.div_add_mod' k f
  have back : ∀ a, (a * f + c) % f = c ∧ (a * f + c) / f = a := fun a => by
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc.1]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ f0, Nat.div_eq_of_lt hc.1, Nat.zero_add]
  refine sum_bij' (fun k _ => k / f + τ) (fun j _ => (j - τ) * f + c) (fun k hk => ?_)
    (fun j hj => ?_) (fun k hk => ?_) (fun j hj => ?_) (fun k hk => ?_)
  · rw [mem_filter, mem_filter, mem_range] at hk
    obtain ⟨⟨kN, mv⟩, kc⟩ := hk
    have e1 := split k kc
    have le : k / f ≤ (N - c) / f := (Nat.le_div_iff_mul_le f0).2 (by omega)
    rw [mem_filter, mem_range, Nat.add_sub_cancel, e1]
    exact ⟨by omega, Nat.le_add_left _ _, kN, mv⟩
  · rw [mem_filter] at hj
    rw [mem_filter, mem_filter, mem_range]
    exact ⟨⟨hj.2.2.1, hj.2.2.2⟩, (back _).1⟩
  · rw [mem_filter] at hk
    rw [Nat.add_sub_cancel]
    exact split k hk.2
  · rw [mem_filter] at hj
    rw [(back _).2, Nat.sub_add_cancel hj.2.1]
  · rw [mem_filter, mem_filter, mem_range] at hk
    obtain ⟨⟨kN, mv⟩, kc⟩ := hk
    have e1 := split k kc
    have le : k / f ≤ (N - c) / f := (Nat.le_div_iff_mul_le f0).2 (by omega)
    have J : partner p r₂ e k = (k / f + τ) * f + d := by
      conv_lhs => rw [← e1]
      rw [partner_add p0 pf, ← Jc, add_mul, add_assoc]
    have T : N - k = (h - (k / f + τ)) * f + turnedRes N f c := by
      have e2 : h - (k / f + τ) = (N - c) / f - k / f := by omega
      have : k / f * f ≤ (N - c) / f * f := Nat.mul_le_mul_right f le
      rw [e2, Nat.sub_mul]
      omega
    rw [J, T]

/-- Split `eq:inverse-sort` into `eq:sort-operator` without requiring a partner for a receiver
which does not move. The coefficient is at the age aligned with the last receiver. -/
theorem inverse_sort_operator_of_pairing {A B D E : Diagram}
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) {N p r₁ r₂ e f : ℕ}
    (sD : span D = N) (p0 : 0 < p)
    (cDE : cellSchur D = cellSchur E) (pf : p ∣ f) (fN : f ≤ N) (hf : f ≠ 0) (S : HField⟦X⟧)
    (rel : ∀ k ≤ N, uA hE k = coeff k (expand f hf S * mk (uA hD)))
    (fitB : ∀ k < N, moved B p r₁ r₂ e k → partner p r₂ e k < N)
    (main : (∑ k ∈ range N, if moved A p r₁ r₂ e k then
        uA hD (partner p r₂ e k) * signal (isConnectedSkew_rotate hD) .X (N - k) else 0)
      = ∑ k ∈ range N, if moved B p r₁ r₂ e k then
        uA hE (partner p r₂ e k) * signal (isConnectedSkew_rotate hE) .X (N - k) else 0) :
    ∑ c ∈ classes p f r₁, coeff (lastAge N f p r₂ e c)
      (phase f (mk (vA (isConnectedSkew_rotate hE))) (turnedRes N f c)
        * sortOp S (classList A N f p r₁ r₂ e c) (classList B N f p r₁ r₂ e c)
          (phase f (mk (uA hD)) (donorRes f p r₂ e c))) = 0 := by
  classical
  have f0 : 0 < f := Nat.pos_of_ne_zero hf
  change (∑ k ∈ range N, if moved A p r₁ r₂ e k then
      uA hD (partner p r₂ e k) * vA (isConnectedSkew_rotate hD) (N - k) else 0)
    = ∑ k ∈ range N, if moved B p r₁ r₂ e k then
      uA hE (partner p r₂ e k) * vA (isConnectedSkew_rotate hE) (N - k) else 0 at main
  rw [sum_moved_classes hD p0 pf f0 fN, sum_moved_classes hE p0 pf f0 fN,
    ← sub_eq_zero, ← sum_sub_distrib] at main
  rw [← main]
  refine sum_congr rfl fun c hc => ?_
  rw [classes, mem_filter, mem_range] at hc
  have cN : c ≤ N := by omega
  set τ := partner p r₂ e c / f with hτ
  set d := donorRes f p r₂ e c with hd
  set v := turnedRes N f c with hv
  set h := lastAge N f p r₂ e c with hh
  have hh' : h = (N - c) / f + τ := rfl
  have df : d < f := Nat.mod_lt _ f0
  have vf : v < f := Nat.mod_lt _ f0
  have Nc : (N - c) / f * f + v = N - c := Nat.div_add_mod' _ _
  have Jc : τ * f + d = partner p r₂ e c := Nat.div_add_mod' _ _
  have four := four_static (f := f) hD hE cDE hf S (fun k hk => rel k (sD ▸ hk))
  set PF := phase f (mk (uA hD)) d with hPF
  set QΦ := phase f (mk (vA (isConnectedSkew_rotate hE))) v with hQΦ
  have op := sum_inverseSort S 1 PF 1 QΦ (classList A N f p r₁ r₂ e c)
    (classList B N f p r₁ r₂ e c) h
  rw [one_mul, one_mul] at op
  rw [← op, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have eU : coeff j PF = uA hD (j * f + d) := by rw [hPF, coeff_phase, coeff_mk]
  have eV : coeff (h - j) QΦ = vA (isConnectedSkew_rotate hE) ((h - j) * f + v) := by
    rw [hQΦ, coeff_phase, coeff_mk]
  -- the turned position of a term with a partner is inside the span
  have inV : τ ≤ j → (h - j) * f + v ≤ N := fun t => by
    have : (h - j) * f ≤ (N - c) / f * f := Nat.mul_le_mul_right f (by omega)
    omega
  have hA' : (classList A N f p r₁ r₂ e c j : HField) * coeff j PF * coeff (h - j) (S * QΦ)
      = (classList A N f p r₁ r₂ e c j : HField) * uA hD (j * f + d)
        * vA (isConnectedSkew_rotate hD) ((h - j) * f + v) := by
    by_cases t : τ ≤ j
    swap
    · rw [classList, ← hτ, ite_eq_right fun c => t c.1]
      simp
    have := (four v vf (h - j) (sD.symm ▸ inV t)).2.2.2
    rw [eU, ← this, coeff_phase, coeff_mk]
  have hB' : (classList B N f p r₁ r₂ e c j : HField) * coeff j (S * PF) * coeff (h - j) QΦ
      = (classList B N f p r₁ r₂ e c j : HField) * uA hE (j * f + d)
        * vA (isConnectedSkew_rotate hE) ((h - j) * f + v) := by
    rw [classList, ← hτ]
    split_ifs with t
    swap
    · simp
    have J : partner p r₂ e ((j - τ) * f + c) = j * f + d := by
      rw [partner_add p0 pf, ← Jc, ← add_assoc, ← add_mul, Nat.sub_add_cancel t.1]
    have mk' := t.2.2
    have lt : j * f + d < N := J ▸ fitB _ t.2.1 mk'
    have := (four d df j (sD.symm ▸ lt.le)).1
    rw [eV, ← this, coeff_phase, coeff_mk]
  rw [hA', hB']

/-- `eq:sort-operator` for the fully paired horizons. -/
theorem inverse_sort_operator {A B D E : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur A = cellSchur B) {N p r₁ r₂ e f : ℕ} (sA : span A = N) (sD : span D = N)
    (sE : span E = N) (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂) (r₁0 : 0 < r₁) (r₂0 : 0 < r₂)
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
    (cDE : cellSchur D = cellSchur E) (pf : p ∣ f) (fN : f ≤ N) (hf : f ≠ 0) (S : HField⟦X⟧)
    (rel : ∀ k ≤ N, uA hE k = coeff k (expand f hf S * mk (uA hD))) :
    ∑ c ∈ classes p f r₁, coeff (lastAge N f p r₂ e c)
      (phase f (mk (vA (isConnectedSkew_rotate hE))) (turnedRes N f c)
        * sortOp S (classList A N f p r₁ r₂ e c) (classList B N f p r₁ r₂ e c)
          (phase f (mk (uA hD)) (donorRes f p r₂ e c))) = 0 := by
  refine inverse_sort_operator_of_pairing hD hE sD (by omega) cDE pf fN hf S rel ?_
    (inverse_sort hA hB hD hE co sA sD sE r₁p r₂p ne r₁0 r₂0 end₁ end₂ same grid DX EX DY EY)
  intro k hk hm
  have fit := (same (k / p)).mp (by rwa [Nat.mul_comm, ← hm.1, Nat.div_add_mod'])
  rwa [Nat.mul_comm] at fit

end SkewExistenceAyb.PhaseCoords.SortForm
