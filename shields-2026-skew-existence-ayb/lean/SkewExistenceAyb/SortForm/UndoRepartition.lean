/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.AllClasses
import SkewExistenceAyb.SortForm.Repartition
import SkewExistenceAyb.Cited.Discharge

/-!
# Undoing a sort on its actual horizons

`subsec:reverse-sort` ("Undo the sort"): transport the moved and retained parts of each donor
separately, using `eq:donor` for a selected donor. For a directed wrap the moved part has a zero
head before it is shifted back. In the turned presentation the unmatched zero receiver lies in
a phase which cannot move, by the retained lag. The transport is checked through each last donor
age and at both physical terminal zeros before applying `ratio_of_repartition`.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Domino
open SkewExistenceAyb.Grids SkewExistenceAyb.Induction SkewExistenceAyb.Classification

private structure Alignment (N p r₁ r₂ e : ℕ) : Prop where
  left_lt : r₁ < p
  right_lt : r₂ < p
  distinct : r₁ ≠ r₂
  left_pos : 0 < r₁
  right_pos : 0 < r₂
  left_end : N % p ≠ r₁
  right_end : N % p ≠ r₂
  paired : ∀ t, p * (t + e) + r₂ < N → p * t + r₁ < N

private abbrev receiver (p r₁ e k : ℕ) : ℕ := (k / p - e) * p + r₁

private def swapAt (C : Diagram) (N p r₁ r₂ e : ℕ) (l : Label) (k : ℕ) : ℕ :=
  if l = .Y ∧ k < N then
    if partner p r₂ e k < N ∧ moved C p r₁ r₂ e k then partner p r₂ e k
    else if k % p = r₂ ∧ e ≤ k / p ∧ moved C p r₁ r₂ e (receiver p r₁ e k) then
      receiver p r₁ e k
    else k
  else k

private theorem age_mod {p r : ℕ} (hr : r < p) (j : ℕ) : (j * p + r) % p = r := by
  rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hr]

private theorem age_div {p r : ℕ} (hr : r < p) (j : ℕ) : (j * p + r) / p = j := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]

private theorem class_mem_iff {p f r₁ c : ℕ} : c ∈ classes p f r₁ ↔ c < f ∧ c % p = r₁ := by
  simp [classes]

private theorem align_partner {N p r₁ r₂ e k : ℕ} (H : Alignment N p r₁ r₂ e)
    (hk : k % p = r₁) :
    receiver p r₁ e (partner p r₂ e k) = k := by
  have back : k / p * p + r₁ = k := hk ▸ Nat.div_add_mod' k p
  rw [partner, receiver, age_div H.right_lt, Nat.add_sub_cancel, back]

private theorem align_receiver {N p r₁ r₂ e k : ℕ} (H : Alignment N p r₁ r₂ e)
    (hk : k % p = r₂) (he : e ≤ k / p) :
    (k < N → receiver p r₁ e k < N) ∧ partner p r₂ e (receiver p r₁ e k) = k := by
  have back : k / p * p + r₂ = k := hk ▸ Nat.div_add_mod' k p
  constructor
  · simpa only [receiver, mul_comm p, Nat.sub_add_cancel he, back] using H.paired (k / p - e)
  · rw [partner, age_div H.left_lt, Nat.sub_add_cancel he, back]

private theorem swap_receiver {C : Diagram} {N p r₁ r₂ e k : ℕ}
    (H : Alignment N p r₁ r₂ e) (hk : k < N) (hr : k % p = r₁) :
    swapAt C N p r₁ r₂ e .Y k =
      if partner p r₂ e k < N ∧ moved C p r₁ r₂ e k then partner p r₂ e k else k := by
  simp [swapAt, hk, hr, H.distinct]

private theorem swap_donor {C : Diagram} {N p r₁ r₂ e k : ℕ}
    (H : Alignment N p r₁ r₂ e) (hk : k < N) (hr : k % p = r₂) :
    swapAt C N p r₁ r₂ e .Y k =
      if e ≤ k / p ∧ moved C p r₁ r₂ e (receiver p r₁ e k) then receiver p r₁ e k else k := by
  simp only [swapAt, hk, hr, true_and, ite_true]
  rw [ite_eq_right fun h => H.distinct (h.2.1.symm.trans hr)]

private theorem swap_lt_inv {C : Diagram} {N p r₁ r₂ e k : ℕ}
    (H : Alignment N p r₁ r₂ e) (hk : k < N) (l : Label) :
    swapAt C N p r₁ r₂ e l k < N ∧
      swapAt C N p r₁ r₂ e l (swapAt C N p r₁ r₂ e l k) = k := by
  cases l
  · simpa [swapAt] using hk
  by_cases hr : k % p = r₁
  · rw [swap_receiver H hk hr]
    split_ifs with hm
    · have inv := align_partner H hr
      have hJ := hm.1
      refine ⟨hJ, ?_⟩
      have he : e ≤ partner p r₂ e k / p := by
        rw [partner, age_div H.right_lt]
        exact Nat.le_add_left _ _
      rw [swap_donor H hJ (age_mod H.right_lt _), inv, ite_eq_left ⟨he, hm.2⟩]
    · rw [swap_receiver H hk hr, ite_eq_right hm]
      exact ⟨hk, rfl⟩
  by_cases hd : k % p = r₂
  · rw [swap_donor H hk hd]
    split_ifs with hm
    · obtain ⟨h, inv⟩ := align_receiver H hd hm.1
      have hI := h hk
      refine ⟨hI, ?_⟩
      rw [swap_receiver H hI (age_mod H.left_lt _), ite_eq_left ⟨inv.symm ▸ hk, hm.2⟩, inv]
    · rw [swap_donor H hk hd, ite_eq_right hm]
      exact ⟨hk, rfl⟩
  have fix : swapAt C N p r₁ r₂ e .Y k = k := by
    simp [swapAt, hk, moved, hr, hd]
  rw [fix, fix]
  exact ⟨hk, rfl⟩

private theorem swap_bit {C Q : Diagram} {N : ℕ} (hC : IsConnectedSkew C) (sC : span C = N)
    {p r₁ r₂ e : ℕ} (H : Alignment N p r₁ r₂ e)
    (XQ : ∀ k ≤ N, bit Q .X k = bit C .X k)
    (YQ : ∀ k ≤ N, bit Q .Y k =
      if k < N ∧ k % p = r₁ ∧ partner p r₂ e k < N then
        min (bit C .Y k) (bit C .Y (partner p r₂ e k))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit C .Y (receiver p r₁ e k)) (bit C .Y k)
      else bit C .Y k) :
    ∀ l, ∀ k ≤ N, bit C l k = bit Q l (swapAt C N p r₁ r₂ e l k) := by
  intro l k hk
  cases l
  · simpa [swapAt] using (XQ k hk).symm
  by_cases hlt : k < N
  swap
  · simp [swapAt, hlt, YQ _ hk]
  by_cases hr : k % p = r₁
  · rw [swap_receiver H hlt hr]
    by_cases hJ : partner p r₂ e k < N
    swap
    · rw [ite_eq_right (fun h => hJ h.1), YQ _ hk, ite_eq_right (fun h => hJ h.2.2),
        ite_eq_right (fun h => H.distinct (hr.symm.trans h.2.1))]
    have inv := align_partner H hr
    have rJ : partner p r₂ e k % p = r₂ := age_mod H.right_lt _
    have b := bit_binary hC .Y (sC.symm ▸ hk)
    have bJ := bit_binary hC .Y (sC.symm ▸ hJ.le)
    by_cases hm : moved C p r₁ r₂ e k
    · rw [ite_eq_left ⟨hJ, hm⟩, YQ _ hJ.le,
        ite_eq_right (fun h => H.distinct (h.2.1.symm.trans rJ)),
        ite_eq_left ⟨hJ, rJ, by rw [partner, age_div H.right_lt]; exact Nat.le_add_left _ _⟩, inv]
      rw [hm.2.1, show bit C .Y (partner p r₂ e k) = 0 from hm.2.2]
      decide
    · rw [ite_eq_right (fun h => hm h.2), YQ _ hk, ite_eq_left ⟨hlt, hr, hJ⟩]
      unfold moved at hm
      change ¬(k % p = r₁ ∧ bit C .Y k = 1 ∧ bit C .Y (partner p r₂ e k) = 0) at hm
      omega
  by_cases hd : k % p = r₂ ∧ e ≤ k / p
  · obtain ⟨h, inv⟩ := align_receiver H hd.1 hd.2
    have hI := h hlt
    have rI : receiver p r₁ e k % p = r₁ := age_mod H.left_lt _
    rw [swap_donor H hlt hd.1]
    have b := bit_binary hC .Y (sC.symm ▸ hk)
    have bI := bit_binary hC .Y (sC.symm ▸ hI.le)
    by_cases hm : moved C p r₁ r₂ e (receiver p r₁ e k)
    · rw [ite_eq_left ⟨hd.2, hm⟩, YQ _ hI.le, ite_eq_left ⟨hI, rI, inv.symm ▸ hlt⟩, inv]
      have z : bit C .Y k = 0 := inv ▸ hm.2.2
      rw [hm.2.1, z]
      decide
    · rw [ite_eq_right (fun h => hm h.2), YQ _ hk, ite_eq_right (fun h => hr h.2.1),
        ite_eq_left ⟨hlt, hd⟩]
      unfold moved at hm
      change ¬(receiver p r₁ e k % p = r₁ ∧ bit C .Y (receiver p r₁ e k) = 1 ∧
        bit C .Y (partner p r₂ e (receiver p r₁ e k)) = 0) at hm
      rw [inv] at hm
      omega
  have noMove : ¬ moved C p r₁ r₂ e k := fun hm => hr hm.1
  rw [swapAt, ite_eq_left ⟨rfl, hlt⟩, ite_eq_right (fun h => noMove h.2),
    ite_eq_right (fun h => hd ⟨h.1, h.2.1⟩), YQ _ hk, ite_eq_right (fun h => hr h.2.1),
    ite_eq_right (fun h => hd h.2)]

private theorem partner_phase {f p r₂ e : ℕ} (p0 : 0 < p) (pf : p ∣ f) (a c : ℕ) :
    partner p r₂ e (a * f + c) =
      (a + partner p r₂ e c / f) * f + donorRes f p r₂ e c := by
  rw [partner_add p0 pf, add_mul, add_assoc, donorRes, Nat.div_add_mod']

private theorem donor_age_lt {N p r₁ r₂ e f c a : ℕ} (H : Alignment N p r₁ r₂ e)
    (same : ∀ t, p * t + r₁ < N → p * (t + e) + r₂ < N)
    (pf : p ∣ f) (hc : c ∈ classes p f r₁) (hk : a * f + c < N) :
    (a + partner p r₂ e c / f) * f + donorRes f p r₂ e c < N := by
  obtain ⟨cf, cp⟩ := class_mem_iff.mp hc
  have kp : (a * f + c) % p = r₁ := by rw [← Nat.mod_mod_of_dvd _ pf, age_mod cf, cp]
  rw [← partner_phase (show 0 < p from by have := H.left_lt; omega) pf]
  have back : (a * f + c) / p * p + r₁ = a * f + c := kp ▸ Nat.div_add_mod' _ _
  simpa only [mul_comm p, back, partner] using same ((a * f + c) / p) (by
    rwa [mul_comm, back])

private theorem receiver_age_lt {N p r₁ r₂ e f c a : ℕ} (H : Alignment N p r₁ r₂ e)
    (p0 : 0 < p) (pf : p ∣ f) (hc : c ∈ classes p f r₁)
    (hk : (a + partner p r₂ e c / f) * f + donorRes f p r₂ e c < N) : a * f + c < N := by
  obtain ⟨cf, cp⟩ := class_mem_iff.mp hc
  have kp : (a * f + c) % p = r₁ := by rw [← Nat.mod_mod_of_dvd _ pf, age_mod cf, cp]
  rw [← partner_phase p0 pf] at hk
  have back : (a * f + c) / p * p + r₁ = a * f + c := kp ▸ Nat.div_add_mod' _ _
  simpa only [mul_comm p, back, partner] using H.paired ((a * f + c) / p) (by
    rwa [mul_comm, ← partner])

private theorem classList_shift {C : Diagram} {N f p r₁ r₂ e c a : ℕ} (hk : a * f + c < N) :
    classList C N f p r₁ r₂ e c (a + partner p r₂ e c / f) =
      if moved C p r₁ r₂ e (a * f + c) then 1 else 0 := by
  simp [classList, hk]

private theorem conv_drop_head {S F G : HField⟦X⟧} (a τ : ℕ)
    (head : ∀ j < τ, coeff j F = 0)
    (shift : ∀ j ≤ a, coeff j G = coeff (j + τ) F) :
    coeff a (S * G) = coeff (a + τ) (S * F) := by
  rw [mul_comm S G, mul_comm S F, coeff_mul, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (a + τ).succ = τ + a.succ by omega, sum_range_add]
  have z : ∑ j ∈ range τ, coeff j F * coeff (a + τ - j) S = 0 :=
    sum_eq_zero fun j hj => by rw [head j (mem_range.mp hj), zero_mul]
  rw [z, zero_add]
  refine sum_congr rfl fun j hj => ?_
  rw [shift j (by simpa using hj), Nat.add_comm j τ, show a + τ - (τ + j) = a - j by omega]

private theorem donor_mod_p {f p r₂ e c : ℕ} (pf : p ∣ f) (hr : r₂ < p) :
    donorRes f p r₂ e c % p = r₂ :=
  (Nat.mod_mod_of_dvd _ pf).trans (age_mod hr _)

private theorem donor_injective {f p r₁ r₂ e : ℕ} {c c' : ℕ}
    (hc : c ∈ classes p f r₁) (hc' : c' ∈ classes p f r₁)
    (h : donorRes f p r₂ e c = donorRes f p r₂ e c') : c = c' := by
  obtain ⟨cf, cp⟩ := class_mem_iff.mp hc
  obtain ⟨cf', cp'⟩ := class_mem_iff.mp hc'
  have J : ∀ x, x % p = r₁ → partner p r₂ e x + r₁ = x + (e * p + r₂) := by
    intro x hx
    have b := Nat.div_add_mod' x p
    rw [hx] at b
    rw [partner, add_mul]
    omega
  have h' : partner p r₂ e c ≡ partner p r₂ e c' [MOD f] := h
  have hh := h'.add_right r₁
  rw [J c cp, J c' cp'] at hh
  have hh' := Nat.ModEq.add_right_cancel' _ hh
  simpa [Nat.ModEq, Nat.mod_eq_of_lt cf, Nat.mod_eq_of_lt cf'] using hh'

private theorem donor_age_bound {N p r₁ r₂ e f c a : ℕ}
    (H : Alignment N p r₁ r₂ e) (p0 : 0 < p) (pf : p ∣ f) (f0 : 0 < f)
    (hc : c ∈ classes p f r₁) (hk : a * f + donorRes f p r₂ e c < N) :
    a ≤ lastAge N f p r₂ e c := by
  by_cases hτ : partner p r₂ e c / f ≤ a
  · have hh : ((a - partner p r₂ e c / f) + partner p r₂ e c / f) * f +
        donorRes f p r₂ e c < N := by rwa [Nat.sub_add_cancel hτ]
    have hh' := receiver_age_lt H p0 pf hc hh
    have := (Nat.le_div_iff_mul_le f0).2 (show (a - partner p r₂ e c / f) * f ≤ N - c by omega)
    unfold lastAge
    omega
  · exact (lt_of_not_ge hτ).le.trans (Nat.le_add_left _ _)

private theorem phase_swap_donor {C Q : Diagram} {N p r₁ r₂ e f c a : ℕ}
    (hQ : IsConnectedSkew Q) (sQ : span Q = N) (H : Alignment N p r₁ r₂ e)
    (p0 : 0 < p) (pf : p ∣ f) (f0 : 0 < f) (hc : c ∈ classes p f r₁)
    (YQ : ∀ k < N, k % p = r₁ → partner p r₂ e k < N →
      bit Q .Y k = min (bit C .Y k) (bit C .Y (partner p r₂ e k)))
    (ha : a * f + donorRes f p r₂ e c < N) :
    signal hQ .Y (swapAt C N p r₁ r₂ e .Y (a * f + donorRes f p r₂ e c)) =
      signal hQ .Y (a * f + donorRes f p r₂ e c) -
        coeff a (diag (classList C N f p r₁ r₂ e c)
          (phase f (mk (uA hQ)) (donorRes f p r₂ e c))) := by
  let d := donorRes f p r₂ e c
  let k := a * f + d
  let τ := partner p r₂ e c / f
  have df : d < f := Nat.mod_lt _ f0
  have kp : k % p = r₂ := by
    rw [← Nat.mod_mod_of_dvd _ pf, show k % f = d from age_mod df a]
    exact donor_mod_p pf H.right_lt
  rw [swap_donor H ha kp, coeff_diag, coeff_phase, coeff_mk]
  change (signal hQ .Y (if e ≤ k / p ∧
    moved C p r₁ r₂ e (receiver p r₁ e k) then receiver p r₁ e k else k)) =
    signal hQ .Y k - (classList C N f p r₁ r₂ e c a : HField) * signal hQ .Y k
  by_cases hτ : τ ≤ a
  · let i := (a - τ) * f + c
    have hJ : partner p r₂ e i = k := by
      rw [show i = (a - τ) * f + c from rfl, partner_phase p0 pf]
      exact congrArg (fun b => b * f + d) (Nat.sub_add_cancel hτ)
    have hkdiv : k / p = i / p + e := by rw [← hJ, partner, age_div H.right_lt]
    obtain ⟨cf, cp⟩ := class_mem_iff.mp hc
    have ip : i % p = r₁ := by rw [← Nat.mod_mod_of_dvd _ pf, show i % f = c from age_mod cf _, cp]
    have hI : receiver p r₁ e k = i := hJ ▸ align_partner H ip
    have hi := hI ▸ (align_receiver H kp (hkdiv.symm ▸ Nat.le_add_left _ _)).1 ha
    have shift : classList C N f p r₁ r₂ e c a = if moved C p r₁ r₂ e i then 1 else 0 := by
      nth_rw 1 [← Nat.sub_add_cancel hτ]
      exact classList_shift hi
    rw [hI, shift]
    have he : e ≤ k / p := hkdiv.symm ▸ Nat.le_add_left _ _
    simp only [he, true_and]
    split_ifs with hm
    · have hz : signal hQ .Y i = 0 := by
        apply signal_eq_zero_of_bit hQ (sQ.symm ▸ hi)
        rw [YQ i hi ip (hJ.symm ▸ ha), hm.2.1, show bit C .Y (partner p r₂ e i) = 0 from hm.2.2]
        decide
      rw [hz, Int.cast_one, one_mul, sub_self]
    · rw [Int.cast_zero, zero_mul, sub_zero]
  · have he : ¬e ≤ k / p := by
      intro he
      let i := receiver p r₁ e k
      have j := (align_receiver H kp he).2
      let c' := i % f
      have hc' : c' ∈ classes p f r₁ := class_mem_iff.mpr
        ⟨Nat.mod_lt _ f0, (Nat.mod_mod_of_dvd _ pf).trans (age_mod H.left_lt _)⟩
      have decomp : i / f * f + c' = i := Nat.div_add_mod' i f
      have j' : (i / f + partner p r₂ e c' / f) * f + donorRes f p r₂ e c' = k := by
        rw [← partner_phase p0 pf, decomp, j]
      have hd : donorRes f p r₂ e c' = d := by
        have := congrArg (· % f) j'
        rwa [age_mod (show donorRes f p r₂ e c' < f from Nat.mod_lt _ f0),
          show k % f = d from age_mod df a] at this
      have eq : c' = c := donor_injective hc' hc hd
      have ha' := congrArg (· / f) j'
      rw [age_div (show donorRes f p r₂ e c' < f from Nat.mod_lt _ f0),
        show k / f = a from age_div df a, eq] at ha'
      exact hτ (ha' ▸ Nat.le_add_left _ _)
    rw [ite_eq_right (fun hm => he hm.1), classList, ite_eq_right (fun hm => hτ hm.1),
      Int.cast_zero, zero_mul, sub_zero]

private theorem phase_swap_receiver {C Q : Diagram} {N p r₁ r₂ e f c a : ℕ}
    (hQ : IsConnectedSkew Q) (sQ : span Q = N) (H : Alignment N p r₁ r₂ e)
    (p0 : 0 < p) (pf : p ∣ f) (hc : c ∈ classes p f r₁)
    (YQ : ∀ k < N, k % p = r₁ → partner p r₂ e k < N →
      bit Q .Y k = min (bit C .Y k) (bit C .Y (partner p r₂ e k)))
    (ha : a * f + c < N) (hJ : partner p r₂ e (a * f + c) < N) :
    signal hQ .Y (swapAt C N p r₁ r₂ e .Y (a * f + c)) = signal hQ .Y (a * f + c) +
      coeff (a + partner p r₂ e c / f) (diag (classList C N f p r₁ r₂ e c)
        (phase f (mk (uA hQ)) (donorRes f p r₂ e c))) := by
  have pmod : (a * f + c) % p = r₁ := by
    rw [← Nat.mod_mod_of_dvd _ pf, age_mod (class_mem_iff.mp hc).1, (class_mem_iff.mp hc).2]
  rw [swap_receiver H ha pmod, coeff_diag, coeff_phase, coeff_mk, classList_shift ha,
    ← partner_phase p0 pf]
  simp only [hJ, true_and]
  split_ifs with hm
  · have hz : signal hQ .Y (a * f + c) = 0 := by
      apply signal_eq_zero_of_bit hQ (sQ.symm ▸ ha)
      rw [YQ _ ha pmod hJ, hm.2.1, show bit C .Y (partner p r₂ e (a * f + c)) = 0 from hm.2.2]
      decide
    rw [hz, Int.cast_one, one_mul, zero_add]
    rfl
  · rw [Int.cast_zero, zero_mul, add_zero]

private theorem clipped_transport {D E : Diagram} {N f : ℕ} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) (sD : span D = N) (sE : span E = N)
    (co : cellSchur D = cellSchur E) (hf : f ≠ 0) (S : HField⟦X⟧)
    (rel : ∀ k ≤ N, uA hE k = coeff k (expand f hf S * mk (uA hD))) :
    ∀ l, ∀ k ≤ N, coeff k (expand f hf S * mk (fun j => if j < N then signal hD l j else 0))
      = if k < N then signal hE l k else 0 := by
  have f0 := Nat.pos_of_ne_zero hf
  have N0 : 0 < N := sD ▸ span_pos hD
  have S0 : coeff 0 S = 1 := by
    have h := rel 0 N0.le
    rw [uA_zero, coeff_expand_mul_sum hf, Nat.zero_div, sum_range_one, zero_mul, Nat.sub_zero,
      coeff_mk, uA_zero, mul_one] at h
    exact h.symm
  have sig : ∀ l, ∀ k ≤ N, coeff k (expand f hf S * mk (signal hD l)) = signal hE l k := by
    intro l k hk
    cases l
    · have h := (four_static hD hE co hf S (fun j hj => rel j (sD ▸ hj))
          (k % f) (Nat.mod_lt k f0) (k / f) (sD.symm ▸ (Nat.div_add_mod' k f).symm ▸ hk)).2.1
      rw [← coeff_phase_expand_mul hf _ _ (Nat.mod_lt k f0), coeff_phase, coeff_phase,
        Nat.div_add_mod', coeff_mk] at h
      exact h.symm
    · exact (rel k hk).symm
  intro l k hk
  by_cases h : k < N
  · rw [ite_eq_left h, ← sig l k hk]
    apply coeff_mul_congr
    intro j hj
    simp [show j < N by omega]
  have ek : k = N := by omega
  subst k
  have sub : ∀ j < N, coeff j (mk (signal hD l) -
      mk (fun j => if j < N then signal hD l j else 0)) = 0 := by
    intro j hj
    simp [hj]
  -- The head of the expanded multiplier is one, so clipping removes exactly the old terminal.
  have ex0 : coeff 0 (expand f hf S) = 1 := by
    simpa only [mul_zero, coeff_expand_mul] using (show coeff (f * 0) (expand f hf S) = 1 by
      rw [coeff_expand_mul, S0])
  have term : signal hD l N = signal hE l N := by
    cases l
    · change vA hD N = vA hE N
      rw [← sD, vA_span, sD, ← sE, vA_span]
      have hl : lastLetter hD = lastLetter hE := Subtype.ext (sD.trans sE.symm)
      simp only [chi, co, hl]
    · change uA hD N = uA hE N
      rw [uA_span_le hD sD.le, uA_span_le hE sE.le]
  have eq := coeff_mul_of_vanishing (G := expand f hf S) sub
  rw [mul_sub, map_sub, sig l N le_rfl, ← coeff_zero_eq_constantCoeff_apply, ex0, one_mul,
    map_sub, coeff_mk, coeff_mk,
    ite_eq_right (lt_irrefl N), sub_zero, term] at eq
  rw [ite_eq_right (lt_irrefl N)]
  exact sub_eq_self.mp eq

private theorem unchanged_phase {C : Diagram} {N p r₁ r₂ e f r a : ℕ}
    (H : Alignment N p r₁ r₂ e) (p0 : 0 < p) (pf : p ∣ f) (f0 : 0 < f)
    (hr : r < f) (noRec : r ∉ classes p f r₁)
    (noDon : ¬∃ c ∈ classes p f r₁, donorRes f p r₂ e c = r) :
    swapAt C N p r₁ r₂ e .Y (a * f + r) = a * f + r := by
  let k := a * f + r
  have kp : k % p ≠ r₁ := by
    rw [← Nat.mod_mod_of_dvd _ pf, show k % f = r from age_mod hr a]
    exact fun h => noRec (class_mem_iff.mpr ⟨hr, h⟩)
  unfold swapAt
  split_ifs with h hm hd
  · exfalso
    exact kp hm.2.1
  · exfalso
    let i := receiver p r₁ e k
    let c := i % f
    have hc : c ∈ classes p f r₁ := class_mem_iff.mpr
      ⟨Nat.mod_lt _ f0, (Nat.mod_mod_of_dvd _ pf).trans (age_mod H.left_lt _)⟩
    have ji : partner p r₂ e i = k := (align_receiver H hd.1 hd.2.1).2
    have je := partner_phase (r₂ := r₂) (e := e) p0 pf (i / f) c
    rw [show i / f * f + c = i from Nat.div_add_mod' i f, ji] at je
    have eq := congrArg (· % f) je
    rw [show k % f = r from age_mod hr a,
      age_mod (show donorRes f p r₂ e c < f from Nat.mod_lt _ f0)] at eq
    exact noDon ⟨c, hc, eq.symm⟩
  · rfl
  · rfl

private theorem transport_repartition {A B D E : Diagram} {N p r₁ r₂ e f : ℕ}
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (sD : span D = N) (sE : span E = N)
    (coDE : cellSchur D = cellSchur E) (H : Alignment N p r₁ r₂ e)
    (pf : p ∣ f) (hf : f ≠ 0) (S : HField⟦X⟧)
    (rel : ∀ k ≤ N, uA hE k = coeff k (expand f hf S * mk (uA hD)))
    (DY : ∀ k < N, k % p = r₁ → partner p r₂ e k < N →
      bit D .Y k = min (bit A .Y k) (bit A .Y (partner p r₂ e k)))
    (EY : ∀ k < N, k % p = r₁ → partner p r₂ e k < N →
      bit E .Y k = min (bit B .Y k) (bit B .Y (partner p r₂ e k)))
    (empty : ∀ c ∈ classes p f r₁, ∀ a, a * f + c < N → N ≤ partner p r₂ e (a * f + c) →
      ∀ j ≤ a, ¬ moved A p r₁ r₂ e (j * f + c) ∧ ¬ moved B p r₁ r₂ e (j * f + c))
    (op : ∀ c ∈ classes p f r₁, ∀ a, a * f + donorRes f p r₂ e c < N →
      coeff a (sortOp S (classList A N f p r₁ r₂ e c) (classList B N f p r₁ r₂ e c)
        (phase f (mk (uA hD)) (donorRes f p r₂ e c))) = 0) :
    ∀ l, ∀ k ≤ N, coeff k (expand f hf S *
      mk (fun j => if j < N then signal hD l (swapAt A N p r₁ r₂ e l j) else 0)) =
      if k < N then signal hE l (swapAt B N p r₁ r₂ e l k) else 0 := by
  have p0 : 0 < p := Nat.zero_lt_of_lt H.left_lt
  have f0 := Nat.pos_of_ne_zero hf
  intro l k hk
  let U := mk (fun j => if j < N then signal hD l j else 0)
  let V := mk (fun j => if j < N then signal hD l (swapAt A N p r₁ r₂ e l j) else 0)
  let r := k % f
  let a := k / f
  have rf : r < f := Nat.mod_lt _ f0
  have ka : a * f + r = k := Nat.div_add_mod' k f
  have inside : ∀ j ≤ a, j * f + r ≤ k :=
    fun j hj => ka ▸ Nat.add_le_add_right (Nat.mul_le_mul_right f hj) r
  have strictly : k < N → ∀ j ≤ a, j * f + r < N := fun h j hj => (inside j hj).trans_lt h
  have base := clipped_transport hD hE sD sE coDE hf S rel l k hk
  change coeff k (expand f hf S * U) = _ at base
  change coeff k (expand f hf S * V) = _
  have mulphase : ∀ Z : HField⟦X⟧, coeff k (expand f hf S * Z) =
      coeff a (S * phase f Z r) := by
    intro Z
    rw [← coeff_phase_expand_mul hf _ _ rf, coeff_phase, ka]
  by_cases hy : l = .Y
  swap
  · have hx : l = .X := by cases l <;> simp_all
    subst l
    simpa [U, V, swapAt] using base
  subst l
  by_cases hr : r ∈ classes p f r₁
  · have rk : k % p = r₁ := (Nat.mod_mod_of_dvd k pf).symm.trans (class_mem_iff.mp hr).2
    have lt : k < N := lt_of_le_of_ne hk (fun eq => H.left_end (eq ▸ rk))
    let τ := partner p r₂ e r / f
    let d := donorRes f p r₂ e r
    let F := diag (classList A N f p r₁ r₂ e r) (phase f (mk (uA hD)) d)
    let G := diag (classList B N f p r₁ r₂ e r) (phase f (mk (uA hE)) d)
    by_cases dh : (a + τ) * f + d < N
    swap
    · have eJ : N ≤ partner p r₂ e (a * f + r) := by
        rw [partner_phase p0 pf]
        exact Nat.le_of_not_gt dh
      have fixed : ∀ j ≤ a, ∀ C : Diagram, ¬ moved C p r₁ r₂ e (j * f + r) →
          swapAt C N p r₁ r₂ e .Y (j * f + r) = j * f + r := by
        intro j hj C hm
        have jp : (j * f + r) % p = r₁ := by
          rw [← Nat.mod_mod_of_dvd _ pf, age_mod rf, (class_mem_iff.mp hr).2]
        rw [swap_receiver H (strictly lt j hj) jp, ite_eq_right (fun h => hm h.2)]
      have cv : ∀ j ≤ a, coeff j (phase f V r) = coeff j (phase f U r) := by
        intro j hj
        have eq := fixed j hj A (empty r hr a (ka.symm ▸ lt) eJ j hj).1
        simp only [coeff_phase, coeff_mk, U, V, eq]
      have fixB := fixed a le_rfl B (empty r hr a (ka.symm ▸ lt) eJ a le_rfl).2
      rw [ka] at fixB
      rw [mulphase, coeff_mul_congr _ cv, ← mulphase, base, fixB]
    have carry : coeff (a + τ) (S * F) = coeff (a + τ) G := by
      have q := op r hr _ dh
      rw [sortOp, map_sub, sub_eq_zero] at q
      rw [coeff_diag, ← (four_static hD hE coDE hf S (fun j hj => rel j (sD ▸ hj))
        d (Nat.mod_lt _ f0) _ (sD.symm ▸ dh.le)).1] at q
      simpa only [F, G, coeff_diag] using q
    let W := mk (fun j => coeff (j + τ) F)
    have cv : ∀ j ≤ a, coeff j (phase f V r) = coeff j (phase f U r + W) := by
      intro j hj
      have h := strictly lt j hj
      simp only [coeff_phase, V, U, W, coeff_mk, h, ite_true, map_add]
      have d' : partner p r₂ e (j * f + r) < N := by
        rw [partner_phase p0 pf]
        have le := Nat.mul_le_mul_right f (Nat.add_le_add_right hj τ)
        exact (Nat.add_le_add_right le d).trans_lt dh
      exact phase_swap_receiver hD sD H p0 pf hr DY h d'
    have zw : ∀ j < τ, coeff j F = 0 := by
      intro j hj
      rw [coeff_diag, classList, ite_eq_right (fun hp => (not_le_of_gt hj) hp.1),
        Int.cast_zero, zero_mul]
    rw [ite_eq_left lt, mulphase, coeff_mul_congr _ cv, mul_add, map_add,
      ← mulphase, base, ite_eq_left lt, conv_drop_head a τ zw (by simp [W]), carry]
    have d' : partner p r₂ e (a * f + r) < N := by rw [partner_phase p0 pf]; exact dh
    have eq := phase_swap_receiver hE sE H p0 pf hr EY (ka.symm ▸ lt) d'
    rw [ka] at eq
    exact eq.symm
  by_cases hd : ∃ c ∈ classes p f r₁, donorRes f p r₂ e c = r
  · obtain ⟨c, hc, dc⟩ := hd
    have rk : k % p = r₂ := by
      rw [← Nat.mod_mod_of_dvd _ pf, show k % f = r from rfl, ← dc]
      exact donor_mod_p pf H.right_lt
    have lt : k < N := lt_of_le_of_ne hk (fun eq => H.right_end (eq ▸ rk))
    let F := diag (classList A N f p r₁ r₂ e c) (phase f (mk (uA hD)) (donorRes f p r₂ e c))
    let G := diag (classList B N f p r₁ r₂ e c) (phase f (mk (uA hE)) (donorRes f p r₂ e c))
    have dh : a * f + donorRes f p r₂ e c < N := by rw [dc, ka]; exact lt
    have carry : coeff a (S * F) = coeff a G := by
      have q := op c hc a dh
      rw [sortOp, map_sub, sub_eq_zero] at q
      rw [coeff_diag, ← (four_static hD hE coDE hf S (fun j hj => rel j (sD ▸ hj))
        (donorRes f p r₂ e c) (Nat.mod_lt _ f0) _ (sD.symm ▸ dh.le)).1] at q
      simpa only [F, G, coeff_diag] using q
    have cv : ∀ j ≤ a, coeff j (phase f V r) = coeff j (phase f U r - F) := by
      intro j hj
      have h := strictly lt j hj
      have eq := phase_swap_donor hD sD H p0 pf f0 hc DY (a := j) (dc.symm ▸ h)
      simpa only [coeff_phase, V, U, F, coeff_mk, h, ite_true, map_sub, dc] using eq
    rw [ite_eq_left lt, mulphase, coeff_mul_congr _ cv, mul_sub, map_sub, ← mulphase, base,
      ite_eq_left lt, carry]
    have eq := phase_swap_donor hE sE H p0 pf f0 hc EY dh
    rw [dc, ka] at eq
    simpa only [G, dc] using eq.symm
  have fixed : ∀ C j, swapAt C N p r₁ r₂ e .Y (j * f + r) = j * f + r :=
    fun _ _ => unchanged_phase H p0 pf f0 rf hr hd
  have cv : ∀ j ≤ a, coeff j (phase f V r) = coeff j (phase f U r) := by
    intro j _
    simp only [coeff_phase, V, U, coeff_mk, fixed]
  rw [mulphase, coeff_mul_congr _ cv, ← mulphase, base, ← ka, fixed]

/-- Undo a sort on its actual paired positions (`subsec:reverse-sort`). An unmatched receiver
phase is preserved provided none of its paired predecessors moves. The donor equations are
required only at physical donor positions. -/
theorem unsort_of_sortOp_on_horizons {A B D E : Diagram}
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (co : cellSchur A = cellSchur B)
    (coDE : cellSchur D = cellSchur E) {N p r₁ r₂ e f : ℕ}
    (sA : span A = N) (sD : span D = N) (sE : span E = N)
    (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂) (r₁0 : 0 < r₁) (r₂0 : 0 < r₂)
    (end₁ : N % p ≠ r₁) (end₂ : N % p ≠ r₂)
    (same : ∀ t, p * (t + e) + r₂ < N → p * t + r₁ < N)
    (DX : ∀ k ≤ N, bit D .X k = bit A .X k) (EX : ∀ k ≤ N, bit E .X k = bit B .X k)
    (DY : ∀ k ≤ N, bit D .Y k =
      if k < N ∧ k % p = r₁ ∧ partner p r₂ e k < N then
        min (bit A .Y k) (bit A .Y (partner p r₂ e k))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit A .Y ((k / p - e) * p + r₁)) (bit A .Y k)
      else bit A .Y k)
    (EY : ∀ k ≤ N, bit E .Y k =
      if k < N ∧ k % p = r₁ ∧ partner p r₂ e k < N then
        min (bit B .Y k) (bit B .Y (partner p r₂ e k))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit B .Y ((k / p - e) * p + r₁)) (bit B .Y k)
      else bit B .Y k)
    (pf : p ∣ f) (hf : f ≠ 0) (S : HField⟦X⟧)
    (rel : ∀ k ≤ N, uA hE k = coeff k (expand f hf S * mk (uA hD)))
    (empty : ∀ c ∈ classes p f r₁, ∀ a, a * f + c < N → N ≤ partner p r₂ e (a * f + c) →
      ∀ j ≤ a, ¬ moved A p r₁ r₂ e (j * f + c) ∧ ¬ moved B p r₁ r₂ e (j * f + c))
    (op : ∀ c ∈ classes p f r₁, ∀ a, a * f + donorRes f p r₂ e c < N →
      coeff a (sortOp S (classList A N f p r₁ r₂ e c) (classList B N f p r₁ r₂ e c)
        (phase f (mk (uA hD)) (donorRes f p r₂ e c))) = 0) :
    ∀ j ≤ N, coeff j (ratio hA hB) = 0 ↔ coeff j (expand f hf S) = 0 := by
  let H : Alignment N p r₁ r₂ e := ⟨r₁p, r₂p, ne, r₁0, r₂0, end₁, end₂, same⟩
  have N0 : 0 < N := sD ▸ span_pos hD
  have sB := (coequal_invariants hA hB co).1.symm.trans sA
  have S0 : constantCoeff (expand f hf S) = 1 := by
    have h := rel 0 N0.le
    rw [uA_zero, coeff_mul, Nat.antidiagonal_zero, sum_singleton, coeff_mk, uA_zero,
      mul_one, coeff_zero_eq_constantCoeff_apply] at h
    exact h.symm
  have zero : ∀ l, swapAt A N p r₁ r₂ e l 0 = 0 := by
    intro l
    have h : ¬moved A p r₁ r₂ e 0 := fun hm => r₁0.ne' (by simpa using hm.1.symm)
    simp [swapAt, h, r₂0.ne]
  refine ratio_of_repartition hA hB hD co sA sD _ S0 (swapAt A N p r₁ r₂ e)
    (fun l k hk => ?_) (fun l k hk => ?_) zero (fun l => by simp [swapAt])
    (swap_bit hA sA H DX DY) (fun l k hk b => ?_)
  · rcases hk.lt_or_eq with h | rfl
    · exact (swap_lt_inv (C := A) H h l).1.le
    · simp [swapAt]
  · rcases hk.lt_or_eq with h | rfl
    · exact (swap_lt_inv (C := A) H h l).2
    · simp [swapAt]
  · rw [transport_repartition hD hE sD sE coDE H pf hf S rel
      (fun k hk hr hj => by rw [DY k hk.le, ite_eq_left ⟨hk, hr, hj⟩])
      (fun k hk hr hj => by rw [EY k hk.le, ite_eq_left ⟨hk, hr, hj⟩]) empty op l k hk]
    split_ifs with lt
    · exact signal_eq_zero_of_bit hE (sE.symm ▸ (swap_lt_inv (C := B) H lt l).1)
        ((swap_bit hB sB H EX EY l k hk).symm.trans b)
    · rfl

/-- Undo the actual sort when each donor's moved part is transported through its last age.
The equation is `eq:donor` on a selected donor and follows from constant lists on static donors. -/
theorem unsort_of_sortOp {A B D E : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (co : cellSchur A = cellSchur B)
    (coDE : cellSchur D = cellSchur E) {N p r₁ r₂ e f : ℕ}
    (sA : span A = N) (sD : span D = N) (sE : span E = N)
    (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂) (r₁0 : 0 < r₁) (r₂0 : 0 < r₂)
    (end₁ : N % p ≠ r₁) (end₂ : N % p ≠ r₂)
    (same : ∀ t, p * t + r₁ < N ↔ p * (t + e) + r₂ < N)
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
    (pf : p ∣ f) (hf : f ≠ 0) (S : HField⟦X⟧)
    (rel : ∀ k ≤ N, uA hE k = coeff k (expand f hf S * mk (uA hD)))
    (op : ∀ c ∈ classes p f r₁, ∀ a ≤ lastAge N f p r₂ e c,
      coeff a (sortOp S (classList A N f p r₁ r₂ e c) (classList B N f p r₁ r₂ e c)
        (phase f (mk (uA hD)) (donorRes f p r₂ e c))) = 0) :
    ∀ j ≤ N, coeff j (ratio hA hB) = 0 ↔ coeff j (expand f hf S) = 0 := by
  let H : Alignment N p r₁ r₂ e := ⟨r₁p, r₂p, ne, r₁0, r₂0, end₁, end₂, fun t => (same t).mpr⟩
  have every : ∀ k < N, k % p = r₁ → partner p r₂ e k < N := by
    intro k hk kp
    have back : k / p * p + r₁ = k := kp ▸ Nat.div_add_mod' _ _
    simpa only [mul_comm p, partner, back] using (same (k / p)).mp (by rwa [mul_comm, back])
  have bits (C Q : Diagram) (h : ∀ k ≤ N, bit Q .Y k =
      if k < N ∧ k % p = r₁ then min (bit C .Y k) (bit C .Y (partner p r₂ e k))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit C .Y (receiver p r₁ e k)) (bit C .Y k)
      else bit C .Y k) (k : ℕ) (hk : k ≤ N) : bit Q .Y k =
        if k < N ∧ k % p = r₁ ∧ partner p r₂ e k < N then
          min (bit C .Y k) (bit C .Y (partner p r₂ e k))
        else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
          max (bit C .Y (receiver p r₁ e k)) (bit C .Y k)
        else bit C .Y k := by
    rw [h k hk]
    have eq : (k < N ∧ k % p = r₁) ↔ k < N ∧ k % p = r₁ ∧ partner p r₂ e k < N :=
      ⟨fun h => ⟨h.1, h.2, every k h.1 h.2⟩, fun h => ⟨h.1, h.2.1⟩⟩
    exact if_congr eq rfl rfl
  refine unsort_of_sortOp_on_horizons hA hB hD hE co coDE sA sD sE r₁p r₂p ne r₁0 r₂0
    end₁ end₂ H.paired DX EX (bits A D DY) (bits B E EY) pf hf S rel ?_ ?_
  · intro c hc a ha hj
    have kp : (a * f + c) % p = r₁ := by
      rw [← Nat.mod_mod_of_dvd _ pf, age_mod (class_mem_iff.mp hc).1, (class_mem_iff.mp hc).2]
    exact (not_le_of_gt (every _ ha kp) hj).elim
  · exact fun c hc a ha => op c hc a (donor_age_bound H (Nat.zero_lt_of_lt r₁p) pf
      (Nat.pos_of_ne_zero hf) hc ha)

/-- The retained lag supplies the common first indicator in `subsec:reverse-sort`.
If the class wraps, age zero is not paired; otherwise both positions lie before the lag. -/
theorem classList_head_eq_of_lag {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (co : cellSchur A = cellSchur B) {N f p r₁ r₂ e q : ℕ} (sA : span A = N)
    (lag : IsLag hA hB q) (hfq : f ≤ q) (f0 : 0 < f) :
    ∀ c ∈ classes p f r₁, classList A N f p r₁ r₂ e c 0 = classList B N f p r₁ r₂ e c 0 := by
  intro c hc
  have cq := (class_mem_iff.mp hc).1.trans_le hfq
  have sAB := (coequal_invariants hA hB co).1
  have cN : c < N := sA ▸ cq.trans lag.lt_span
  by_cases hτ : partner p r₂ e c / f = 0
  · have dq := (Nat.div_eq_zero_iff_lt f0).mp hτ |>.trans_le hfq
    have hc' := (word_eq_of_lt_lag hA hB sAB lag cq).2
    have hd' := (word_eq_of_lt_lag hA hB sAB lag dq).2
    have hm : moved A p r₁ r₂ e c ↔ moved B p r₁ r₂ e c := by
      change (c % p = r₁ ∧ wordY A c = 1 ∧ wordY A (partner p r₂ e c) = 0) ↔
        (c % p = r₁ ∧ wordY B c = 1 ∧ wordY B (partner p r₂ e c) = 0)
      rw [hc', hd']
    simp only [classList, hτ, Nat.zero_le, Nat.sub_zero, zero_mul, zero_add, cN, true_and, hm]
  · simp [classList, hτ]

/-- The old quotient is gridded at the pitch of the sorted chart (`subsec:reverse-sort`).
This covers both fully paired sorts and the turned equal-age sort with unmatched zero receivers.
The selected donor is transported by `eq:donor`; it need not move as a whole class. -/
theorem sorted_pair_gridded_on_horizons {N' : ℕ} (below : OrientedBelow N')
    {A B D E F G : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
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
    (hne' : ¬IsTranslate F G) (prim : gridDivisor hF hG = 1) (hsp : 2 * M ≤ N')
    (first : ∀ c ∈ classes p f r₁,
      classList A N f p r₁ r₂ e c 0 = classList B N f p r₁ r₂ e c 0) :
    ∀ j ≤ N, ¬f ∣ j → coeff j (ratio hA hB) = 0 := by
  classical
  let H : Alignment N p r₁ r₂ e := ⟨r₁p, r₂p, ne, r₁0, r₂0, end₁, end₂, paired⟩
  have f0 := Nat.pos_of_ne_zero hf
  have p0 := Nat.zero_lt_of_lt r₂p
  have fM := Nat.le_mul_of_pos_left f M0
  have fN : f ≤ N := by omega
  have N0 : 0 < N := f0.trans_le fN
  obtain ⟨S, cDE, rel, static, selected⟩ :=
    sorted_identities_on_horizons hA hB hD hE hF hG co sA sD sE r₁p r₂p ne r₁0 r₂0 end₁ end₂
    paired mode zeroA zeroB grid DX EX DY EY evenp odd₁ even₂ pf hf hw hN M0 sF sG hco
    hpY hpX labY labX hne evenY evenX evenw unselX portD portE off hP sP pre first
  obtain ⟨S', rel', supp⟩ := outer_support hD hE hF hG hf hw (sD.trans hN) (sE.trans hN)
    sF sG hco hpY hpX hne portD portE off
  have SS : ∀ s < M, coeff s S = coeff s S' := by
    have d : (X : HField⟦X⟧) ^ N ∣
        (expand f hf S - expand f hf S') * mk (uA hD) := by
      refine X_pow_dvd_iff.mpr fun j hj => ?_
      rw [sub_mul, map_sub, ← rel j hj.le, ← rel' j (hN ▸ hj), sub_self]
    have u : mk (uA hD) * (mk (uA hD))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_mk, uA_zero]
      exact one_ne_zero)
    have d' := d.mul_right (mk (uA hD))⁻¹
    rw [mul_assoc, u, mul_one, X_pow_dvd_iff] at d'
    intro s hs
    have le := Nat.mul_le_mul_right f (show s + 1 ≤ M by omega)
    rw [add_mul, one_mul] at le
    have eq := d' (f * s) (by rw [mul_comm f]; omega)
    rwa [map_sub, sub_eq_zero, coeff_expand_mul, coeff_expand_mul] at eq
  have static_const : ∀ c ∈ classes p f r₁, (Label.Y, donorRes f p r₂ e c) ≠ pY →
      ∀ a ≤ lastAge N f p r₂ e c,
        classList A N f p r₁ r₂ e c a = classList A N f p r₁ r₂ e c 0 ∧
        classList B N f p r₁ r₂ e c a = classList A N f p r₁ r₂ e c 0 := by
    intro c hc unselected
    let h := lastAge N f p r₂ e c
    let wa := classList A N f p r₁ r₂ e c
    let wb := classList B N f p r₁ r₂ e c
    by_cases moves : ∃ j ≤ h, wa j ≠ 0 ∨ wb j ≠ 0
    swap
    · have zA : ∀ j ≤ h, wa j = 0 := fun j hj => not_not.mp (fun z => moves ⟨j, hj, .inl z⟩)
      have zB : ∀ j ≤ h, wb j = 0 := fun j hj => not_not.mp (fun z => moves ⟨j, hj, .inr z⟩)
      intro a ha
      exact ⟨(zA a ha).trans (zA 0 (Nat.zero_le _)).symm,
        (zB a ha).trans (zA 0 (Nat.zero_le _)).symm⟩
    obtain ⟨hlo, hle⟩ : M - 1 ≤ h ∧ h ≤ M :=
      pairing_lastAge_bounds r₂p end₁ pf hf hw hN M0 mode hc
    have const := sort_lists_const Cited.pitch Cited.fixedInnerMark Cited.faithfulComposition
      below hF hG hco hne' prim (sF.symm ▸ hsp) (n := h + 1) (by rw [sF]; omega) wa wb
      (fun i _ => by unfold wa classList; split_ifs <;> simp) (first c hc) (fun s hs a ha => by
        apply static c hc unselected moves s _ a (by omega)
        rw [SS s (by omega)]
        exact fun z => hs ((supp s).1 z))
    exact fun a ha => const a (by omega)
  have static_zero : ∀ c ∈ classes p f r₁, (Label.Y, donorRes f p r₂ e c) ≠ pY →
      ∀ a ≤ lastAge N f p r₂ e c,
        coeff a (sortOp S (classList A N f p r₁ r₂ e c) (classList B N f p r₁ r₂ e c)
          (phase f (mk (uA hD)) (donorRes f p r₂ e c))) = 0 :=
    fun c hc unsel a ha => sortOp_of_const _ _ (static_const c hc unsel) ha
  have sB : span B = N := (coequal_invariants hA hB co).1.symm.trans sA
  have guard (C Q : Diagram) (sC : span C = N)
      (z : ∀ k < N, k % p = r₁ → N ≤ partner p r₂ e k → bit C .Y k = 0)
      (YQ : ∀ k ≤ N, bit Q .Y k =
        if k < N ∧ k % p = r₁ then min (bit C .Y k) (bit C .Y (partner p r₂ e k))
        else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
          max (bit C .Y (receiver p r₁ e k)) (bit C .Y k)
        else bit C .Y k) :
      ∀ k ≤ N, bit Q .Y k =
        if k < N ∧ k % p = r₁ ∧ partner p r₂ e k < N then
          min (bit C .Y k) (bit C .Y (partner p r₂ e k))
        else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
          max (bit C .Y (receiver p r₁ e k)) (bit C .Y k)
        else bit C .Y k := by
    intro k hk
    rw [YQ k hk]
    by_cases left : k < N ∧ k % p = r₁
    swap
    · have no : ¬(k < N ∧ k % p = r₁ ∧ partner p r₂ e k < N) :=
        fun h => left ⟨h.1, h.2.1⟩
      rw [ite_eq_right left, ite_eq_right no]
    by_cases right : partner p r₂ e k < N
    · rw [ite_eq_left left, ite_eq_left ⟨left.1, left.2, right⟩]
    · have no : ¬(k < N ∧ k % p = r₁ ∧ partner p r₂ e k < N) := fun h => right h.2.2
      have nr : ¬(k < N ∧ k % p = r₂ ∧ e ≤ k / p) :=
        fun h => ne (left.2.symm.trans h.2.1)
      have zJ : bit C .Y (partner p r₂ e k) = 0 :=
        bitY_of_span_le (sC.symm ▸ N0) (sC.symm ▸ Nat.le_of_not_gt right)
      rw [ite_eq_left left, ite_eq_right no, ite_eq_right nr, zJ,
        z k left.1 left.2 (Nat.le_of_not_gt right), min_self]
  have empty : ∀ c ∈ classes p f r₁, ∀ a, a * f + c < N → N ≤ partner p r₂ e (a * f + c) →
      ∀ j ≤ a, ¬ moved A p r₁ r₂ e (j * f + c) ∧ ¬ moved B p r₁ r₂ e (j * f + c) := by
    intro c hc a ha hm
    obtain ⟨cf, cp⟩ := class_mem_iff.mp hc
    have kp (j : ℕ) : (j * f + c) % p = r₁ := by
      rw [← Nat.mod_mod_of_dvd _ pf, age_mod cf, cp]
    rcases mode with he | same
    swap
    · have fit := donor_age_lt H same pf hc ha
      rw [partner_phase p0 pf] at hm
      exact (not_le_of_gt fit hm).elim
    have dform : donorRes f p r₂ e c = partner p r₂ e c :=
      Nat.mod_eq_of_lt (he.symm ▸ partner_lt_of_same_age pf r₂p cf)
    have dlt : donorRes f p r₂ e c < f := Nat.mod_lt _ f0
    have τ : partner p r₂ e c / f = 0 := Nat.div_eq_of_lt (dform ▸ dlt)
    have hm' : N ≤ a * f + donorRes f p r₂ e c := by rwa [partner_add p0 pf, ← dform] at hm
    have age : a = M := by
      rcases lt_trichotomy a M with lo | eq | hi
      · have le := Nat.mul_le_mul_right f (show a + 1 ≤ M by omega)
        rw [add_mul, one_mul] at le
        omega
      · exact eq
      · have le := Nat.mul_le_mul_right f (show M + 1 ≤ a by omega)
        rw [add_mul, one_mul] at le
        omega
    have alast : a = lastAge N f p r₂ e c := by
      have up := (pairing_lastAge_bounds r₂p end₁ pf hf hw hN M0 (.inl he) hc).2
      have le : a ≤ (N - c) / f := (Nat.le_div_iff_mul_le f0).mpr (by omega)
      simp only [lastAge, τ, add_zero] at up ⊢
      omega
    have short : w < donorRes f p r₂ e c := by
      rw [age, hN] at hm'
      refine lt_of_le_of_ne (by omega) fun eq => end₂ ?_
      rw [hN, ← Nat.mod_mod_of_dvd _ pf, Nat.mul_add_mod', Nat.mod_eq_of_lt hw, eq]
      exact donor_mod_p pf r₂p
    have offY : (Label.Y, donorRes f p r₂ e c) ≠ pY := by
      intro eq
      have er : donorRes f p r₂ e c = pY.2 := (Prod.ext_iff.1 eq).2
      rw [er] at short
      exact (not_le_of_gt short) hpY
    have atEnd : classList A N f p r₁ r₂ e c a = 0 := by
      have hz := zeroA _ ha (kp a) hm
      simpa only [τ, add_zero, ite_eq_right (fun m : moved A p r₁ r₂ e (a * f + c) =>
        zero_ne_one (hz.symm.trans m.2.1))] using
        (classList_shift (C := A) (p := p) (r₁ := r₁) (r₂ := r₂) (e := e) ha)
    have head0 := (static_const c hc offY a alast.le).1.symm.trans atEnd
    intro j hj
    have hjN := (Nat.add_le_add_right (Nat.mul_le_mul_right f hj) c).trans_lt ha
    obtain ⟨u, v⟩ := static_const c hc offY j (hj.trans alast.le)
    have ca := classList_shift (C := A) (p := p) (r₁ := r₁) (r₂ := r₂) (e := e) hjN
    have cb := classList_shift (C := B) (p := p) (r₁ := r₁) (r₂ := r₂) (e := e) hjN
    rw [τ, add_zero, u, head0] at ca
    rw [τ, add_zero, v, head0] at cb
    exact ⟨fun m => zero_ne_one (ca.trans (ite_eq_left m)),
      fun m => zero_ne_one (cb.trans (ite_eq_left m))⟩
  have undo := unsort_of_sortOp_on_horizons hA hB hD hE co cDE sA sD sE r₁p r₂p ne r₁0 r₂0
    end₁ end₂ paired DX EX (guard A D sA zeroA DY) (guard B E sB zeroB EY) pf hf S rel empty
    (fun c hc a fit => by
      have le := donor_age_bound H p0 pf f0 hc fit
      by_cases sel : (Label.Y, donorRes f p r₂ e c) = pY
      · exact selected c hc sel static_zero a le
      · exact static_zero c hc sel a le)
  intro j hj nd
  exact (undo j hj).mpr (coeff_expand_of_not_dvd f hf S nd)

/-- The inverse sort exit for fully paired horizons, including the forward directed case. -/
theorem sorted_pair_gridded_of_repartition {N' : ℕ} (below : OrientedBelow N')
    {A B D E F G : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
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
    (hne' : ¬IsTranslate F G) (prim : gridDivisor hF hG = 1) (hsp : 2 * M ≤ N')
    (first : ∀ c ∈ classes p f r₁,
      classList A N f p r₁ r₂ e c 0 = classList B N f p r₁ r₂ e c 0) :
    ∀ j ≤ N, ¬f ∣ j → coeff j (ratio hA hB) = 0 := by
  have H : Alignment N p r₁ r₂ e := ⟨r₁p, r₂p, ne, r₁0, r₂0, end₁, end₂, fun t => (same t).mpr⟩
  have fit : ∀ k < N, k % p = r₁ → ¬N ≤ partner p r₂ e k := by
    intro k hk kr miss
    have back : k / p * p + r₁ = k := kr ▸ Nat.div_add_mod' k p
    have lt := (same (k / p)).mp (by rwa [mul_comm, back])
    exact (not_le_of_gt (show partner p r₂ e k < N by
      simpa only [partner, mul_comm p] using lt)) miss
  exact sorted_pair_gridded_on_horizons below hA hB hD hE hF hG co sA sD sE r₁p r₂p ne r₁0 r₂0
    end₁ end₂ H.paired (.inr fun t => (same t).mp)
    (fun k hk kr miss => (fit k hk kr miss).elim) (fun k hk kr miss => (fit k hk kr miss).elim)
    grid DX EX DY EY evenp odd₁ even₂ pf hf hw hN M0 sF sG hco hpY hpX labY labX hne
    evenY evenX evenw
    unselX portD portE off hP sP pre hne' prim hsp first

/-- In the turned presentation of `subsec:reverse-sort`, a receiver class with an unmatched zero
at its final age cannot move as a constant one on its paired ages. Turning back would put a unit
of support at the first visit and a zero at the retained lag, with no competing convolution term. -/
theorem unmatched_receiver_no_moves {A B : Diagram}
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (co : cellSchur A = cellSchur B) {N p f r₁ r₂ q c a : ℕ} (sA : span A = N)
    (r₁0 : 0 < r₁) (pf : p ∣ f) (r₂p : r₂ < p)
    (q0 : 0 < q) (qN : q < N) (fq : f ∣ q)
    (oldGrid : ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hA hB) = 0)
    (lagZero : ∀ j, 0 < j → j < q → coeff j (ratio hA hB) = 0)
    (lagNonzero : coeff q (ratio hA hB) ≠ 0)
    (hc : c ∈ classes p f r₁) (ha : a * f + c < N) (miss : N ≤ partner p r₂ 0 (a * f + c))
    (zeroA : bit A .Y (a * f + c) = 0) (zeroB : bit B .Y (a * f + c) = 0)
    (const : ∀ j < a,
      classList A N f p r₁ r₂ 0 c j = classList A N f p r₁ r₂ 0 c 0 ∧
      classList B N f p r₁ r₂ 0 c j = classList A N f p r₁ r₂ 0 c 0) :
    ∀ j ≤ a, ¬ moved A p r₁ r₂ 0 (j * f + c) ∧ ¬ moved B p r₁ r₂ 0 (j * f + c) := by
  let k := a * f + c
  let i := N - k
  obtain ⟨cf, cp⟩ := class_mem_iff.mp hc
  have p0 : 0 < p := Nat.zero_lt_of_lt r₂p
  have f0 : 0 < f := Nat.zero_lt_of_lt cf
  have c0 : 0 < c := by
    by_contra! z
    have e : c = 0 := by omega
    rw [e, Nat.zero_mod] at cp
    omega
  have k0 : 0 < k := by dsimp [k]; omega
  have τ : partner p r₂ 0 c / f = 0 := Nat.div_eq_of_lt (partner_lt_of_same_age pf r₂p cf)
  have miss' : N ≤ a * f + partner p r₂ 0 c := by rwa [partner_add p0 pf] at miss
  have ip : i < p := by
    have h := Nat.div_add_mod' k p
    have kp : k % p = r₁ := by
      rw [← Nat.mod_mod_of_dvd _ pf, show k % f = c from age_mod cf _, cp]
    rw [kp] at h
    change N ≤ (k / p + 0) * p + r₂ at miss
    rw [add_zero] at miss
    change N - k < p
    omega
  obtain ⟨t, qt⟩ := fq
  have t0 : 0 < t := by
    by_contra! z
    have : t = 0 := by omega
    simp [this, q0.ne'] at qt
  have ta : t ≤ a := by
    by_contra! z
    have le := Nat.mul_le_mul_right f (show a + 1 ≤ t by omega)
    rw [add_mul, one_mul, mul_comm t, ← qt] at le
    have pcf := partner_lt_of_same_age pf r₂p cf
    omega
  have wa (C : Diagram) (j : ℕ) (hj : j ≤ a) :
      classList C N f p r₁ r₂ 0 c j = if moved C p r₁ r₂ 0 (j * f + c) then 1 else 0 := by
    have le := Nat.mul_le_mul_right f hj
    have lt : j * f + c < N := by omega
    simpa only [τ, add_zero] using
      (classList_shift (C := C) (p := p) (r₁ := r₁) (r₂ := r₂) (e := 0) lt)
  suffices notOne : classList A N f p r₁ r₂ 0 c 0 ≠ 1 by
    intro j hj
    rcases hj.lt_or_eq with lt | rfl
    · exact ⟨fun m => notOne ((const j lt).1.symm.trans ((wa A j lt.le).trans (ite_eq_left m))),
        fun m => notOne ((const j lt).2.symm.trans ((wa B j lt.le).trans (ite_eq_left m)))⟩
    · exact ⟨fun m => zero_ne_one (zeroA.symm.trans m.2.1),
        fun m => zero_ne_one (zeroB.symm.trans m.2.1)⟩
  intro one
  have ja : a - t < a := by omega
  have mA : moved A p r₁ r₂ 0 ((a - t) * f + c) := by
    have e := (wa A _ ja.le).symm.trans ((const _ ja).1.trans one)
    by_contra m
    rw [ite_eq_right m] at e
    exact zero_ne_one e
  have mB : moved B p r₁ r₂ 0 ((a - t) * f + c) := by
    have e := (wa B _ ja.le).symm.trans ((const _ ja).2.trans one)
    by_contra m
    rw [ite_eq_right m] at e
    exact zero_ne_one e
  let hA' := isConnectedSkew_rotate hA
  let hB' := isConnectedSkew_rotate hB
  have sB : span B = N := (coequal_invariants hA hB co).1.symm.trans sA
  have sa' : span (rotate A) = N := span_rotate.trans sA
  have sb' : span (rotate B) = N := span_rotate.trans sB
  have zlt : i + q < N := by
    have le := Nat.mul_le_mul_right f ta
    rw [mul_comm t, ← qt] at le
    change N - (a * f + c) + q < N
    omega
  have flip : ∀ {C : Diagram} (hC : IsConnectedSkew C) (sC : span C = N) (x : ℕ) (hx : x ≤ N),
      bit (rotate C) .X x = 1 - bit C .Y (N - x) := by
    intro C hC sC x hx
    rw [bit_rotate hC (sC.symm ▸ hx), sC]
    rfl
  have tail : N - (i + q) = (a - t) * f + c := by
    rw [Nat.sub_mul, mul_comm t, ← qt]
    change N - (N - (a * f + c) + q) = a * f - q + c
    have le := Nat.mul_le_mul_right f ta
    rw [mul_comm t, ← qt] at le
    omega
  have vA0 : vA hA' (i + q) = 0 := by
    apply signal_eq_zero_of_bit hA' (l := .X) (sa'.symm ▸ zlt)
    rw [flip hA sA _ zlt.le, tail, mA.2.1, sub_self]
  have vB0 : vA hB' (i + q) = 0 := by
    apply signal_eq_zero_of_bit hB' (l := .X) (sb'.symm ▸ zlt)
    rw [flip hB sB _ zlt.le, tail, mB.2.1, sub_self]
  have vBne : vA hB' i ≠ 0 := by
    apply signal_ne_zero_of_bit hB' (l := .X) (sb'.symm ▸ (show i < N by omega))
    rw [flip hB sB _ (by omega), show N - i = k by omega, zeroB, sub_zero]
  have Rj (j : ℕ) (hj : j ≤ i + q) :
      coeff j (ratio hB' hA') = coeff j (ratio hA hB) :=
    (paired_ratio hA hB co (sA.symm ▸ hj.trans zlt.le)).symm
  have rel : ratio hB' hA' * mk (vA hB') = mk (vA hA') := by
    rw [mk_vA_eq, mk_vA_eq, ← ratio_mul hB' hA']
    ring
  have eq := congrArg (coeff (i + q)) rel
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk, vA0,
    sum_eq_single q] at eq
  · rw [coeff_mk, show i + q - q = i by omega, Rj q (by omega)] at eq
    exact (mul_ne_zero lagNonzero vBne) eq
  · intro j hj jq
    have le := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rcases Nat.eq_zero_or_pos j with rfl | jp
    · rw [Nat.sub_zero, coeff_mk, vB0, mul_zero]
    rcases lt_or_gt_of_ne jq with h | h
    · rw [Rj j le, lagZero j jp h, zero_mul]
    · have nd : ¬p ∣ j := by
        intro pj
        have diff := Nat.dvd_sub pj (pf.trans (show f ∣ q from ⟨t, qt⟩))
        have := Nat.le_of_dvd (show 0 < j - q by omega) diff
        omega
      rw [Rj j le, oldGrid j (le.trans zlt.le) nd, zero_mul]
  · simp

private theorem supported_at_lag {A B : Diagram} {q : ℕ}
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (lag : IsLag hA hB q)
    (S : HField⟦X⟧) (rel : ∀ k ≤ q, uA hB k = coeff k (S * mk (uA hA))) :
    0 < q ∧ (∀ j, 0 < j → j < q → coeff j S = 0) ∧ coeff q S ≠ 0 := by
  have q0 : 0 < q := Nat.pos_of_ne_zero fun h => lag.differ (by rw [h, uA_zero, uA_zero])
  let U := mk (uA hA)
  have U0 : constantCoeff U = 1 := by rw [constantCoeff_mk, uA_zero]
  have prod : ∀ j ≤ q, coeff j ((S - 1) * U) = uA hB j - uA hA j := by
    intro j hj
    rw [sub_mul, map_sub, one_mul, ← rel j hj, coeff_mk]
  have vanish : (X : HField⟦X⟧) ^ q ∣ (S - 1) * U := by
    refine X_pow_dvd_iff.mpr fun j hj => ?_
    rw [prod j hj.le, lag.agree j hj, sub_self]
  have vanish' := vanish.mul_right U⁻¹
  rw [mul_assoc, PowerSeries.mul_inv_cancel _ (U0 ▸ one_ne_zero), mul_one] at vanish'
  have hi := coeff_mul_of_vanishing (G := U) (X_pow_dvd_iff.mp vanish')
  rw [mul_comm U, U0, one_mul, prod q le_rfl, map_sub, coeff_one,
    ite_eq_right q0.ne', sub_zero] at hi
  refine ⟨q0, ?_, fun hz => lag.differ (sub_eq_zero.mp (hi.trans hz))⟩
  intro j j0 jq
  have eq := X_pow_dvd_iff.mp vanish' j jq
  rwa [map_sub, coeff_one, ite_eq_right j0.ne', sub_zero] at eq

/-- Undo the manuscript's turned directed sort: use the donor equation only through the real
donor horizon. At each unmatched zero receiver, constancy and the retained lag force its
entire class to stay fixed. -/
theorem unsort_turned_of_sortOp {A B D E : Diagram}
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (co : cellSchur A = cellSchur B)
    (coDE : cellSchur D = cellSchur E) {N p r₁ r₂ f q : ℕ}
    (sA : span A = N) (sD : span D = N) (sE : span E = N)
    (r₁0 : 0 < r₁) (r₁₂ : r₁ < r₂) (r₂p : r₂ < p)
    (end₁ : N % p ≠ r₁) (end₂ : N % p ≠ r₂)
    (DX : ∀ k ≤ N, bit D .X k = bit A .X k) (EX : ∀ k ≤ N, bit E .X k = bit B .X k)
    (DY : ∀ k ≤ N, bit D .Y k =
      if k < N ∧ k % p = r₁ ∧ partner p r₂ 0 k < N then
        min (bit A .Y k) (bit A .Y (partner p r₂ 0 k))
      else if k < N ∧ k % p = r₂ then
        max (bit A .Y (k / p * p + r₁)) (bit A .Y k)
      else bit A .Y k)
    (EY : ∀ k ≤ N, bit E .Y k =
      if k < N ∧ k % p = r₁ ∧ partner p r₂ 0 k < N then
        min (bit B .Y k) (bit B .Y (partner p r₂ 0 k))
      else if k < N ∧ k % p = r₂ then
        max (bit B .Y (k / p * p + r₁)) (bit B .Y k)
      else bit B .Y k)
    (pf : p ∣ f) (hf : f ≠ 0) (S : HField⟦X⟧)
    (rel : ∀ k ≤ N, uA hE k = coeff k (expand f hf S * mk (uA hD)))
    (oldGrid : ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hA hB) = 0)
    (oldLag : IsLag hA hB q) (sortedLag : IsLag hD hE q)
    (zero : ∀ k < N, k % p = r₁ → N ≤ partner p r₂ 0 k →
      bit A .Y k = 0 ∧ bit B .Y k = 0)
    (const : ∀ c ∈ classes p f r₁, ∀ a, a * f + c < N → N ≤ partner p r₂ 0 (a * f + c) →
      ∀ j < a, classList A N f p r₁ r₂ 0 c j = classList A N f p r₁ r₂ 0 c 0 ∧
        classList B N f p r₁ r₂ 0 c j = classList A N f p r₁ r₂ 0 c 0)
    (op : ∀ c ∈ classes p f r₁, ∀ a, a * f + donorRes f p r₂ 0 c < N →
      coeff a (sortOp S (classList A N f p r₁ r₂ 0 c) (classList B N f p r₁ r₂ 0 c)
        (phase f (mk (uA hD)) (donorRes f p r₂ 0 c))) = 0) :
    ∀ j ≤ N, ¬f ∣ j → coeff j (ratio hA hB) = 0 := by
  have qN : q < N := sA ▸ oldLag.lt_span
  obtain ⟨q0, lagZero, lagNonzero⟩ :=
    supported_at_lag hA hB oldLag (ratio hA hB) (fun j _ => by rw [ratio_mul, coeff_mk])
  obtain ⟨-, -, nonzero⟩ :=
    supported_at_lag hD hE sortedLag (expand f hf S) (fun j hj => rel j (hj.trans qN.le))
  have fq : f ∣ q := by
    by_contra nd
    exact nonzero (coeff_expand_of_not_dvd f hf S nd)
  have carry := unsort_of_sortOp_on_horizons hA hB hD hE co coDE sA sD sE (r₁₂.trans r₂p)
    r₂p r₁₂.ne r₁0 (r₁0.trans r₁₂) end₁ end₂
    (fun t (h : p * (t + 0) + r₂ < N) => by simp only [add_zero] at h; omega)
    DX EX (by simpa only [Nat.zero_le, and_true, Nat.sub_zero] using DY)
    (by simpa only [Nat.zero_le, and_true, Nat.sub_zero] using EY) pf hf S rel
    (fun c hc a ha miss => by
      have kp : (a * f + c) % p = r₁ := by
        rw [← Nat.mod_mod_of_dvd _ pf, age_mod (class_mem_iff.mp hc).1, (class_mem_iff.mp hc).2]
      obtain ⟨zA, zB⟩ := zero _ ha kp miss
      exact unmatched_receiver_no_moves hA hB co sA r₁0 pf r₂p q0 qN fq oldGrid lagZero lagNonzero
        hc ha miss zA zB (const c hc a ha miss)) op
  intro j hj nd
  exact (carry j hj).mpr (coeff_expand_of_not_dvd f hf S nd)

/-- A connected sort of unequal horizons: with `p = 4` and `f = 8`, the pair `5, 7`
really moves, while the unmatched receiver `9` and its phase stay fixed. The witness uses a
literal arrow to isolate the repartition from the primitive-chart hypotheses. -/
theorem turned_repartition_witness :
    ∃ A D : Diagram, ∃ (hA : IsConnectedSkew A) (hD : IsConnectedSkew D),
      span A = 10 ∧ span D = 10 ∧
      moved A 4 1 3 0 5 ∧ 10 ≤ partner 4 3 0 9 ∧ bit A .Y 9 = 0 ∧ bit D .Y 9 = 0 ∧
      bit D .Y 5 = 0 ∧ bit D .Y 7 = 1 ∧
      ∀ j ≤ 10, coeff j (ratio hA hA) = 0 ↔ coeff j (expand 8 (by decide) (1 : HField⟦X⟧)) = 0 := by
  let X : ℕ → ℤ := fun k => if 6 ≤ k then 1 else 0
  let Y : Bool → ℕ → ℤ := fun sorted k =>
    if k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 ∨ k = (if sorted then 7 else 5) then 1 else 0
  have closed (sorted : Bool) : ClosedWord 10 X (Y sorted) := by
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
    · cases sorted <;> decide
    · cases sorted <;> decide
    · intro k _ _
      simp only [X, Y]
      split_ifs <;> simp
    · intro k hk
      cases sorted <;> interval_cases k <;> decide
    · cases sorted <;> decide
  obtain ⟨A, hA, sA, bA, -⟩ := exists_connectedSkew_of_closedWord (closed false)
  obtain ⟨D, hD, sD, bD, -⟩ := exists_connectedSkew_of_closedWord (closed true)
  have yA (k : ℕ) (hk : k ≤ 10) : bit A .Y k = Y false k := (bA k hk).2
  have yD (k : ℕ) (hk : k ≤ 10) : bit D .Y k = Y true k := (bD k hk).2
  have DX : ∀ k ≤ 10, bit D .X k = bit A .X k := by
    intro k hk
    change 1 - wordX D k = 1 - wordX A k
    rw [(bA k hk).1, (bD k hk).1]
  have DY : ∀ k ≤ 10, bit D .Y k =
      if k < 10 ∧ k % 4 = 1 ∧ partner 4 3 0 k < 10 then
        min (bit A .Y k) (bit A .Y (partner 4 3 0 k))
      else if k < 10 ∧ k % 4 = 3 ∧ 0 ≤ k / 4 then
        max (bit A .Y (receiver 4 1 0 k)) (bit A .Y k)
      else bit A .Y k := by
    intro k hk
    rw [yD k hk, yA k hk]
    have both : (k < 10 ∧ k % 4 = 3 ∧ 0 ≤ k / 4) → receiver 4 1 0 k ≤ 10 := by
      intro h
      change (k / 4 - 0) * 4 + 1 ≤ 10
      omega
    by_cases h : k < 10 ∧ k % 4 = 1 ∧ partner 4 3 0 k < 10
    · rw [ite_eq_left h, yA _ h.2.2.le]
      interval_cases k <;> first | decide | contradiction
    rw [ite_eq_right h]
    by_cases s : k < 10 ∧ k % 4 = 3 ∧ 0 ≤ k / 4
    · rw [ite_eq_left s, yA _ (both s)]
      interval_cases k <;> first | decide | contradiction
    rw [ite_eq_right s]
    interval_cases k <;> first | decide | contradiction
  have hm : moved A 4 1 3 0 5 := by
    change 5 % 4 = 1 ∧ bit A .Y 5 = 1 ∧ bit A .Y 7 = 0
    rw [yA _ (by decide), yA _ (by decide)]
    decide
  refine ⟨A, D, hA, hD, sA, sD, hm, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [yA _ (by decide)]
    decide
  · rw [yD _ (by decide)]
    decide
  · rw [yD _ (by decide)]
    decide
  · rw [yD _ (by decide)]
    decide
  · refine unsort_of_sortOp_on_horizons hA hA hD hD rfl rfl sA sD sD
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun t (h : 4 * (t + 0) + 3 < 10) => by omega) DX DX DY DY (by decide)
      (by decide) 1 (fun k _ => by simp) ?_ (fun _ _ _ _ => by simp [sortOp])
    intro c hc a ha hm' j hj
    obtain ⟨cf, cp⟩ := class_mem_iff.mp hc
    have ca : c = 1 ∨ c = 5 := by omega
    have aa : a ≤ 1 := by omega
    rw [partner_add (by decide : 0 < 4) (by decide : 4 ∣ 8)] at hm'
    have cae : c = 1 ∧ a = 1 := by
      rcases ca with rfl | rfl
      · change 10 ≤ a * 8 + 3 at hm'
        omega
      · change 10 ≤ a * 8 + 7 at hm'
        omega
    obtain ⟨rfl, rfl⟩ := cae
    have none : ¬moved A 4 1 3 0 (j * 8 + 1) := by
      intro m
      have le : j * 8 + 1 ≤ 10 := by omega
      have y := m.2.1
      rw [yA _ le] at y
      interval_cases j <;> simp [Y] at y
    exact ⟨none, none⟩

end SkewExistenceAyb.PhaseCoords.SortForm
