/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.SlotTransport
import SkewExistenceAyb.Grids.SeparateTransport

/-!
# No split of a port

`cor:no-split`, from `prop:exact-grid` (`ExactGridStatement`): a primitive nonliteral arrow of span
`m` with `2 m ≤ N` does not carry a nontrivial partition of the occupied list of a port separately
onto the two parts of the target port.  The two parts and the other port are placed on the
positions of a pair of span `2 m + 1` whose multiplier is the old one at doubled powers, and three
of its four slots at pitch two vary.
-/

open private specialize_input num input_eq_num injective_of_ports exists_coord sig_eq_zero
  from SkewExistenceAyb.Induction.Quotient

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

variable {D E : Diagram}

/-- A linear identity between the ratio of `D → E` and a signal of `D` holds at every
specialization of the letters at which the two proper determinants do not vanish. -/
private theorem specialize_identity (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (TD : Seats D) (TE : Seats E) (φ0 : Lambda →+* HField)
    (φD : φ0 TD.properDet ≠ 0) (φE : φ0 TE.properDet ≠ 0)
    (U0 U1 S0 : PowerSeries HField)
    (hU0 : ∀ n, coeff n U0 = φ0 (num TD n) / φ0 TD.properDet)
    (hU1 : ∀ n, coeff n U1 = φ0 (num TE n) / φ0 TE.properDet)
    (hS0 : S0 * U0 = U1) (l : Label) (P : Finset ℕ) (j : ℕ)
    (h : ∑ i ∈ P, coeff (j - i) (ratio hD hE) * sig hD l i = 0) :
    ∑ i ∈ P, coeff (j - i) S0 *
      (match l with
        | .X => coeff i (PowerSeries.mk (fun k => φ0 (hPos k)) * U0)
        | .Y => coeff i U0) = 0 := by
  set ι := algebraMap Lambda HField with hι
  have ιinj : Function.Injective ι := IsFractionRing.injective Lambda HField
  set δ : Lambda := TD.properDet * TE.properDet with hδ
  have δ0 : δ ≠ 0 := mul_ne_zero TD.properDet_ne_zero TE.properDet_ne_zero
  set A := Localization.Away δ
  set al : Lambda →+* A := algebraMap Lambda A with hal
  set inv : A := IsLocalization.Away.invSelf δ with hinv
  have alinv : al δ * inv = 1 := IsLocalization.Away.mul_invSelf δ
  have lifts : ∀ g : Lambda →+* HField, g δ ≠ 0 → ∃ f : A →+* HField,
      (∀ p, f (al p) = g p) ∧ ∀ p, f (al p * inv) = g p / g δ := by
    intro g hg
    refine ⟨IsLocalization.Away.lift δ (g := g) (isUnit_iff_ne_zero.2 hg),
      fun p => IsLocalization.Away.lift_eq _ _ _, fun p => ?_⟩
    have h1 := congrArg (IsLocalization.Away.lift (S := A) δ (g := g) (isUnit_iff_ne_zero.2 hg))
      alinv
    rw [map_mul, map_one, IsLocalization.Away.lift_eq] at h1
    rw [map_mul, IsLocalization.Away.lift_eq, eq_inv_of_mul_eq_one_right h1, div_eq_mul_inv]
  have ι0 : ι δ ≠ 0 := (map_ne_zero_iff ι ιinj).2 δ0
  have φδ : φ0 δ ≠ 0 := by rw [hδ, map_mul]; exact mul_ne_zero φD φE
  obtain ⟨ι', ι'al, ι'div⟩ := lifts ι ι0
  obtain ⟨ψ, ψal, ψdiv⟩ := lifts φ0 φδ
  have ι'inj : Function.Injective ι' := by
    refine (injective_iff_map_eq_zero ι').2 fun x hx => ?_
    obtain ⟨⟨p, s⟩, h⟩ := IsLocalization.surj (Submonoid.powers δ) x
    have h1 := congrArg ι' h
    change ι' (x * al s) = ι' (al p) at h1
    rw [map_mul, hx, zero_mul, ι'al] at h1
    have p0 : p = 0 := ιinj (by rw [← h1, map_zero])
    have u : IsUnit (al s) := IsLocalization.map_units A s
    change x * al s = al p at h
    rw [p0, map_zero] at h
    exact u.mul_left_eq_zero.1 h
  set aD : ℕ → A := fun n => al (num TD n * TE.properDet) * inv with haD
  set aE : ℕ → A := fun n => al (num TE n * TD.properDet) * inv with haE
  have gD : ∀ (g : Lambda →+* HField), g TE.properDet ≠ 0 → ∀ n,
      g (num TD n * TE.properDet) / g δ = g (num TD n) / g TD.properDet := by
    intro g h2 n
    rw [hδ, map_mul, map_mul, mul_div_mul_right _ _ h2]
  have gE : ∀ (g : Lambda →+* HField), g TD.properDet ≠ 0 → ∀ n,
      g (num TE n * TD.properDet) / g δ = g (num TE n) / g TE.properDet := by
    intro g h1 n
    rw [hδ, map_mul, map_mul, mul_comm (g TD.properDet), mul_div_mul_right _ _ h1]
  have ιD : ι TD.properDet ≠ 0 := TD.properDet_map_ne_zero
  have ιE : ι TE.properDet ≠ 0 := TE.properDet_map_ne_zero
  have uDrep : ∀ n, uA hD n = ι (num TD n) / ι TD.properDet := fun n => by
    rw [uA_eq_input hD TD, input_eq_num]
  have uErep : ∀ n, uA hE n = ι (num TE n) / ι TE.properDet := fun n => by
    rw [uA_eq_input hE TE, input_eq_num]
  have ι'D : ∀ n, ι' (aD n) = uA hD n := fun n => by
    simp only [haD]
    rw [ι'div, gD ι ιE, uDrep]
  have ι'E : ∀ n, ι' (aE n) = uA hE n := fun n => by
    simp only [haE]
    rw [ι'div, gE ι ιD, uErep]
  have ψD : ∀ n, ψ (aD n) = coeff n U0 := fun n => by
    simp only [haD]
    rw [ψdiv, gD φ0 φE, hU0]
  have ψE : ∀ n, ψ (aE n) = coeff n U1 := fun n => by
    simp only [haE]
    rw [ψdiv, gE φ0 φD, hU1]
  have aD0 : constantCoeff (mk aD) = ((1 : Aˣ) : A) := by
    rw [constantCoeff_mk, Units.val_one]
    exact ι'inj (by rw [ι'D, uA_zero, map_one])
  set SA : PowerSeries A := mk aE * invOfUnit (mk aD) 1 with hSA
  have SAD : SA * mk aD = mk aE := by
    rw [hSA, mul_assoc, invOfUnit_mul _ _ aD0, mul_one]
  have ι'S : PowerSeries.map ι' SA = ratio hD hE := by
    have h1 := congrArg (PowerSeries.map ι') SAD
    have eD : PowerSeries.map ι' (mk aD) = mk (uA hD) := by
      ext n; rw [coeff_map, coeff_mk, coeff_mk, ι'D]
    have eE : PowerSeries.map ι' (mk aE) = mk (uA hE) := by
      ext n; rw [coeff_map, coeff_mk, coeff_mk, ι'E]
    rw [map_mul, eD, eE, ← ratio_mul hD hE] at h1
    refine mul_right_cancel₀ (b := mk (uA hD)) (fun c => ?_) h1
    have := congrArg (coeff 0) c
    rw [coeff_mk, uA_zero, map_zero] at this
    exact one_ne_zero this
  have ψS : PowerSeries.map ψ SA = S0 := by
    have h1 := congrArg (PowerSeries.map ψ) SAD
    have eD : PowerSeries.map ψ (mk aD) = U0 := by
      ext n; rw [coeff_map, coeff_mk, ψD]
    have eE : PowerSeries.map ψ (mk aE) = U1 := by
      ext n; rw [coeff_map, coeff_mk, ψE]
    rw [map_mul, eD, eE, ← hS0] at h1
    refine mul_right_cancel₀ (b := U0) (fun c => ?_) h1
    have := congrArg (coeff 0) c
    rw [← ψD, map_zero] at this
    have e : aD 0 = 1 := ι'inj (by rw [ι'D, uA_zero, map_one])
    rw [e, map_one] at this
    exact one_ne_zero this
  set aV : ℕ → A := fun n => ∑ k ∈ range (n + 1), al (hPos (n - k)) * aD k with haV
  have sigs : ∀ (g : A →+* HField) (H W : PowerSeries HField),
      (∀ k, g (al (hPos k)) = coeff k H) → (∀ n, g (aD n) = coeff n W) →
      ∀ n, g (aV n) = coeff n (H * W) := by
    intro g H W hH hW n
    rw [mul_comm, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [haV, map_sum, map_mul, hH, hW]
    exact sum_congr rfl fun k _ => mul_comm _ _
  have key : ∀ (asig : ℕ → A) (s b : ℕ → HField), (∀ i, ι' (asig i) = s i) →
      (∀ i, ψ (asig i) = b i) → ∑ i ∈ P, coeff (j - i) (ratio hD hE) * s i = 0 →
      ∑ i ∈ P, coeff (j - i) S0 * b i = 0 := by
    intro asig s b h1 h2 h3
    have idA : ∑ i ∈ P, coeff (j - i) SA * asig i = 0 := by
      refine ι'inj ?_
      rw [map_sum, map_zero, ← h3]
      exact sum_congr rfl fun i _ => by rw [map_mul, h1, ← coeff_map, ι'S]
    have := congrArg ψ idA
    rw [map_sum, map_zero] at this
    rw [← this]
    exact sum_congr rfl fun i _ => by rw [map_mul, h2, ← coeff_map, ψS]
  cases l
  · refine key aV (vA hD) _ (fun n => ?_) (sigs ψ _ U0 (fun k => by rw [ψal, coeff_mk]) ψD) h
    have e : mk hK * mk (uA hD) = mk (vA hD) := (mk_vA hD).symm
    have := sigs ι' (mk hK) (mk (uA hD)) (fun k => by rw [ι'al, coeff_mk]; rfl)
      (fun n => by rw [ι'D, coeff_mk]) n
    rwa [e, coeff_mk] at this
  · exact key aD (uA hD) _ ι'D ψD h

/-! ### The pair of span `2 m + 1` -/

/-- The words with the bits `p` of one part at the even positions of the first label, a constant
list on the second, and at the odd positions the bits `q` of the other port and `r` of the other
part. -/
private theorem exists_split_words {m : ℕ} (m0 : 0 < m) {X Y : ℕ → ℤ} (cw : ClosedWord m X Y)
    (p q r : ℕ → ℤ) (p01 : ∀ i ≤ m, p i = 0 ∨ p i = 1) (q01 : ∀ i ≤ m, q i = 0 ∨ q i = 1)
    (r01 : ∀ i ≤ m, r i = 0 ∨ r i = 1) (sum : ∀ i ≤ m, p i + q i + r i - 1 = Y i - X i)
    (p0 : p 0 = 1) (_pm : p m = 0) (qm : q m = 0) (rm : r m = 0) :
    ∃ A : Diagram, IsConnectedSkew A ∧ span A = 2 * m + 1 ∧
      (∀ i ≤ m, bit A .Y (2 * i) = p i ∧ bit A .X (2 * i) = 1) ∧
      ∀ i ≤ m, bit A .Y (2 * i + 1) = q i ∧ bit A .X (2 * i + 1) = r i := by
  set X' : ℕ → ℤ := fun k => if k % 2 = 0 then 0 else 1 - r (k / 2) with hX'
  set Y' : ℕ → ℤ := fun k => if k % 2 = 0 then p (k / 2) else q (k / 2) with hY'
  have even : ∀ i, X' (2 * i) = 0 ∧ Y' (2 * i) = p i := by
    intro i
    simp only [hX', hY', Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left i two_pos, and_self]
  have odd : ∀ i, X' (2 * i + 1) = 1 - r i ∧ Y' (2 * i + 1) = q i := by
    intro i
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp only [hX', hY', h1, h2, one_ne_zero, ite_false, and_self]
  have hodd : ∀ i ≤ m, wordHeight X' Y' (2 * i + 1) = wordHeight X Y i := by
    intro i
    induction i with
    | zero =>
      intro _
      have h1 : wordHeight X' Y' 0 = 1 := by
        rw [wordHeight_zero]
        have := even 0
        rw [mul_zero] at this
        rw [this.1, this.2, p0, sub_zero]
      have h2 : wordHeight X Y 0 = 1 := by
        rw [wordHeight_zero, cw.cap_zero.1, cw.cap_zero.2, sub_zero]
      have s0 := sum 0 (Nat.zero_le _)
      have o0 := odd 0
      rw [mul_zero] at o0 ⊢
      rw [wordHeight_succ, h1, h2]
      have a1 := o0.1
      have a2 := o0.2
      have c := cw.cap_zero
      omega
    | succ i ih =>
      intro hi
      have e : 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 := by ring
      have e' : 2 * i + 1 + 1 = 2 * (i + 1) := by ring
      rw [e, wordHeight_succ, wordHeight_succ, ih (by omega), wordHeight_succ X Y i,
        show 2 * i + 1 + 1 + 1 = 2 * (i + 1) + 1 by ring, e', (even (i + 1)).1, (even (i + 1)).2,
        (odd (i + 1)).1, (odd (i + 1)).2]
      have := sum (i + 1) hi
      omega
  have heven : ∀ i, i + 1 ≤ m → wordHeight X' Y' (2 * (i + 1)) = wordHeight X Y i + p (i + 1) := by
    intro i hi
    have e : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
    rw [e, wordHeight_succ, hodd i (by omega), ← e, (even (i + 1)).1, (even (i + 1)).2, sub_zero]
  have h0 : wordHeight X' Y' 0 = 1 := by
    rw [wordHeight_zero]
    have := even 0
    rw [mul_zero] at this
    rw [this.1, this.2, p0, sub_zero]
  have closed : ClosedWord (2 * m + 1) X' Y' := by
    refine ⟨by omega, ?_, ?_, fun k hk hk2 => ?_, fun k hk => ?_, ?_⟩
    · have := even 0
      rw [mul_zero] at this
      exact ⟨this.2.trans p0, this.1⟩
    · exact ⟨(odd m).2.trans qm, by rw [(odd m).1, rm, sub_zero]⟩
    · rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
      · rw [(even i).1, (even i).2]
        exact ⟨Or.inl rfl, p01 i (by omega)⟩
      · rw [(odd i).1, (odd i).2]
        refine ⟨?_, q01 i (by omega)⟩
        rcases r01 i (by omega) with h | h <;> omega
    · rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
      · rcases i with _ | i
        · rw [mul_zero, h0]
          exact one_pos
        rw [heven i (by omega)]
        have := cw.height_pos i (by omega)
        rcases p01 (i + 1) (by omega) with h | h <;> omega
      · rw [hodd i (by omega)]
        exact cw.height_pos i (by omega)
    · rw [hodd m le_rfl]
      exact cw.height_span
  obtain ⟨A, hA, sA, w, -⟩ := exists_connectedSkew_of_closedWord closed
  refine ⟨A, hA, sA, fun i hi => ?_, fun i hi => ?_⟩
  · have h := w (2 * i) (by omega)
    simp only [bit, SkewRestorationClock.Words.support, h.1, h.2, (even i).1, (even i).2, sub_zero,
      and_self]
  · have h := w (2 * i + 1) (by omega)
    simp only [bit, SkewRestorationClock.Words.support, h.1, h.2, (odd i).1, (odd i).2,
      sub_sub_cancel, and_self]

/-- **`cor:no-split`**, from `prop:exact-grid` under `E_{<N}`.  `B` is the part of the port `l`
containing the head and `C` its target part; `S` carries the signal restricted to `B` onto
positions of `C`, and the rest of the port off `C`.  Then there is no rest. -/
theorem no_split {N : ℕ} (hgrid : ExactGridStatement N) (hN : OrientedBelow N)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (co : cellSchur D = cellSchur E)
    (hne : ¬IsTranslate D E) (prim : gridDivisor hD hE = 1) (hsp : 2 * span D ≤ N) (l : Label)
    (B C : Finset ℕ) (B0 : 0 ∈ B) (hB : ∀ i ∈ B, i < span D ∧ bit D l i = 1)
    (hC : ∀ i ∈ C, i < span D ∧ bit E l i = 1)
    (hsep : ∀ j ≤ span D, j ∉ C →
      ∑ i ∈ B.filter (· ≤ j), coeff (j - i) (ratio hD hE) * sig hD l i = 0)
    (hrest : ∀ j ∈ C, ∑ i ∈ ((range (span D)).filter fun i => i ∉ B ∧ bit D l i = 1).filter (· ≤ j),
      coeff (j - i) (ratio hD hE) * sig hD l i = 0) :
    ∀ i < span D, bit D l i = 1 → i ∈ B := by
  classical
  by_contra hex
  simp only [not_forall, exists_prop] at hex
  obtain ⟨i1, i1m, i1l, i1B⟩ := hex
  set m := span D with hm
  have m0 : 0 < m := span_pos hD
  have sE : span E = m := (coequal_invariants hD hE co).1.symm
  have bin : ∀ (F : Diagram) (hF : IsConnectedSkew F) (lab : Label) (n : ℕ), n ≤ span F →
      bit F lab n = 0 ∨ bit F lab n = 1 := by
    intro F hF lab n hn
    have := (closedWord_wordX_wordY hF).binary_le hn
    cases lab <;> simp only [bit, SkewRestorationClock.Words.support] <;> omega
  have zm : ∀ (F : Diagram), IsConnectedSkew F → span F = m → ∀ lab, bit F lab m = 0 := by
    intro F hF sF lab
    rw [← sF]
    exact bit_span hF lab
  have o0 : ∀ (F : Diagram) lab, bit F lab 0 = 1 := fun F lab => bit_zero F lab
  have C0 : 0 ∈ C := by
    by_contra c
    have h := hsep 0 (Nat.zero_le _) c
    have e : B.filter (· ≤ 0) = {0} := by
      ext i
      simp only [mem_filter, Nat.le_zero, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ B0, h⟩⟩
    have s0 : sig hD l 0 = 1 := by
      cases l
      exacts [vA_zero hD, uA_zero hD]
    rw [e, sum_singleton, Nat.sub_zero, constantCoeff_ratio, s0, mul_one] at h
    exact one_ne_zero h
  -- the two pairs of words
  have build : ∀ (F : Diagram) (hF : IsConnectedSkew F), span F = m → ∀ (G : Finset ℕ), 0 ∈ G →
      (∀ i ∈ G, i < m ∧ bit F l i = 1) →
      ∃ A : Diagram, IsConnectedSkew A ∧ span A = 2 * m + 1 ∧
        (∀ i ≤ m, bit A .Y (2 * i) = (if i ∈ G then 1 else 0) ∧ bit A .X (2 * i) = 1) ∧
        ∀ i ≤ m, bit A .Y (2 * i + 1) = bit F l.swap i ∧
          bit A .X (2 * i + 1) = if i ∈ G then 0 else bit F l i := by
    intro F hF sF G G0 hG
    have cw := closedWord_wordX_wordY hF
    rw [sF] at cw
    have mG : m ∉ G := fun c => (hG m c).1.ne rfl
    refine exists_split_words m0 cw (fun i => if i ∈ G then 1 else 0) (fun i => bit F l.swap i)
      (fun i => if i ∈ G then 0 else bit F l i) (fun i _ => by split_ifs <;> simp)
      (fun i hi => bin F hF _ i (by omega)) (fun i hi => ?_) (fun i hi => ?_) (ite_eq_left G0)
      (ite_eq_right mG) (zm F hF sF _) ((ite_eq_right mG).trans (zm F hF sF _))
    · split_ifs
      · exact Or.inl rfl
      exact bin F hF _ i (by omega)
    · have e : bit F .X i + bit F .Y i - 1 = wordY F i - wordX F i := by
        simp only [bit, SkewRestorationClock.Words.support]
        ring
      split_ifs with h
      · have := (hG i h).2
        cases l <;> simp only [Label.swap] at this ⊢ <;> omega
      · cases l <;> simp only [Label.swap] <;> omega
  obtain ⟨A, hA, sA, evA, odA⟩ := build D hD hm.symm B B0 hB
  obtain ⟨A', hA', sA', evA', odA'⟩ := build E hE sE C C0 hC
  have mB : m ∉ B := fun c => (hB m c).1.ne rfl
  -- the data on the positions of `D`
  set γ : HField := sig hA .Y 1 with hγ
  set aL : ℕ → HField := fun i =>
    if i < m then (if i ∈ B then sig hA .Y (2 * i) else sig hA .X (2 * i + 1)) else 0 with haL
  set aQ : ℕ → HField := fun i => if i < m then sig hA .Y (2 * i + 1) / γ else 0 with haQ
  set a : Label → ℕ → HField := fun lab => if lab = l then aL else aQ with ha
  have al_ : a l = aL := by simp only [ha, ite_true]
  have swne : l.swap ≠ l := by cases l <;> decide
  have al' : a l.swap = aQ := by simp only [ha, ite_eq_right swne]
  have two : ∀ lab : Label, lab = l ∨ lab = l.swap := by
    intro lab
    cases lab <;> cases l <;> simp [Label.swap]
  have b1 : bit A .Y 1 = 1 := by
    have h := (odA 0 (Nat.zero_le _)).1
    rw [mul_zero, zero_add, o0 D] at h
    exact h
  have γ0 : γ ≠ 0 := by
    obtain ⟨c, hc, -⟩ := exists_coord hA (l := .Y) (k := 1) one_pos (by omega) b1
    have h := (coords_algebraicIndependent hA).ne_zero c
    rwa [hc] at h
  have head : ∀ lab, a lab 0 = 1 := by
    intro lab
    rcases two lab with rfl | rfl
    · rw [al_]
      simp only [haL, ite_eq_left m0, ite_eq_left B0, mul_zero]
      exact uA_zero hA
    · rw [al']
      simp only [haQ, ite_eq_left m0, mul_zero, zero_add]
      exact div_self γ0
  have top : ∀ lab, ∀ j, m ≤ j → a lab j = 0 := by
    intro lab j h
    rcases two lab with rfl | rfl
    · rw [al_]; simp only [haL, ite_eq_right (not_lt.2 h)]
    · rw [al']; simp only [haQ, ite_eq_right (not_lt.2 h)]
  have zs : ∀ lab (k : ℕ), k < 2 * m + 1 → bit A lab k = 0 → sig hA lab k = 0 :=
    fun lab k hk h => sig_eq_zero hA (sA.symm ▸ hk) h
  have sup : ∀ lab, ∀ j < m, bit D lab j = 0 → a lab j = 0 := by
    intro lab j hj h
    rcases two lab with e | e
    · rw [e] at h ⊢
      rw [al_]
      have jB : j ∉ B := fun c => by
        have := (hB j c).2
        omega
      simp only [haL, ite_eq_left hj, ite_eq_right jB]
      refine zs .X _ (by omega) ?_
      rw [(odA j hj.le).2, ite_eq_right jB, h]
    · rw [e] at h ⊢
      rw [al']
      simp only [haQ, ite_eq_left hj]
      rw [zs .Y _ (by omega) (by rw [(odA j hj.le).1, h]), zero_div]
  have ind : AlgebraicIndependent ℚ
      (Sum.elim (fun j : inPos D => a .Y j.1) (fun j : outPos D => a .X j.1)) := by
    set pos : Label → ℕ → Label × ℕ := fun lab j =>
      if lab = l then (if j ∈ B then (.Y, 2 * j) else (.X, 2 * j + 1)) else (.Y, 2 * j + 1)
      with hpos
    have inD : ∀ j ∈ inPos D, 0 < j ∧ j < m ∧ bit D .Y j = 1 := by
      intro j hj
      obtain ⟨h0, hm'⟩ := mem_erase.mp hj
      obtain ⟨hr, h1⟩ := mem_filter.mp hm'
      obtain ⟨T⟩ := nonempty_seats hD
      obtain ⟨i, hi⟩ := T.mem_boundaryY.mp hm'
      have := T.y_lt i
      exact ⟨by omega, by omega, h1⟩
    have outD : ∀ j ∈ outPos D, 0 < j ∧ j < m ∧ bit D .X j = 1 := by
      intro j hj
      obtain ⟨hm', hn⟩ := mem_sdiff.mp hj
      rw [mem_Ioo, ← hm] at hm'
      refine ⟨hm'.1, hm'.2, ?_⟩
      rcases bin D hD .X j (by omega) with h | h
      · simp only [bit, SkewRestorationClock.Words.support] at h
        exact absurd (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩) hn
      · exact h
    have good : ∀ lab j, 0 < j → j < m → bit D lab j = 1 → 0 < (pos lab j).2 ∧
        (pos lab j).2 < 2 * m + 1 ∧ bit A (pos lab j).1 (pos lab j).2 = 1 := by
      intro lab j j0 jm h
      simp only [hpos]
      split_ifs with e jB
      · exact ⟨by omega, by omega, by rw [(evA j jm.le).1, ite_eq_left jB]⟩
      · exact ⟨by omega, by omega, by rw [(odA j jm.le).2, ite_eq_right jB, ← e]; exact h⟩
      · have e' : lab = l.swap := (two lab).resolve_left e
        exact ⟨by omega, by omega, by rw [(odA j jm.le).1, ← e']; exact h⟩
    have split : ∀ lab j lab' j', 0 < j → 0 < j' → pos lab j = pos lab' j' →
        lab = lab' ∧ j = j' := by
      intro lab j lab' j' j0 j0' e
      simp only [hpos] at e
      rcases two lab with h | h <;> rcases two lab' with h' | h' <;>
        simp only [h, h', ite_true, ite_eq_right swne] at e ⊢
      · split_ifs at e <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and, true_and] at e <;>
          exact ⟨trivial, by omega⟩
      · split_ifs at e with jB <;>
          simp only [Prod.mk.injEq, reduceCtorEq, false_and, true_and] at e
        omega
      · split_ifs at e with jB <;>
          simp only [Prod.mk.injEq, reduceCtorEq, false_and, true_and] at e
        omega
      · simp only [Prod.mk.injEq, true_and] at e
        exact ⟨trivial, by omega⟩
    have notone : ∀ lab j, 0 < j → pos lab j ≠ (.Y, 1) := by
      intro lab j j0 e
      simp only [hpos] at e
      split_ifs at e <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and, true_and] at e <;> omega
    let v : (inPos D ⊕ outPos D) ⊕ Unit → Label × ℕ :=
      Sum.elim (Sum.elim (fun j => pos .Y j.1) (fun j => pos .X j.1)) (fun _ => (.Y, 1))
    have vgood : ∀ i, 0 < (v i).2 ∧ (v i).2 < 2 * m + 1 ∧ bit A (v i).1 (v i).2 = 1 := by
      rintro ((j | j) | u)
      · obtain ⟨j0, jm, h⟩ := inD j.1 j.2
        exact good .Y j.1 j0 jm h
      · obtain ⟨j0, jm, h⟩ := outD j.1 j.2
        exact good .X j.1 j0 jm h
      · exact ⟨one_pos, show (1 : ℕ) < 2 * m + 1 by omega, b1⟩
    have ex := fun i => exists_coord hA (vgood i).1 (sA.symm ▸ (vgood i).2.1) (vgood i).2.2
    choose f hf hfp using ex
    have vinj : Function.Injective v := by
      rintro ((j | j) | u) ((j' | j') | u') e <;> simp only [v, Sum.elim_inl, Sum.elim_inr] at e
      · rw [Subtype.ext (split _ _ _ _ (inD j.1 j.2).1 (inD j'.1 j'.2).1 e).2]
      · exact absurd (split _ _ _ _ (inD j.1 j.2).1 (outD j'.1 j'.2).1 e).1 (by decide)
      · exact absurd e (notone _ _ (inD j.1 j.2).1)
      · exact absurd (split _ _ _ _ (outD j.1 j.2).1 (inD j'.1 j'.2).1 e).1 (by decide)
      · rw [Subtype.ext (split _ _ _ _ (outD j.1 j.2).1 (outD j'.1 j'.2).1 e).2]
      · exact absurd e (notone _ _ (outD j.1 j.2).1)
      · exact absurd e.symm (notone _ _ (inD j'.1 j'.2).1)
      · exact absurd e.symm (notone _ _ (outD j'.1 j'.2).1)
      · rfl
    have finj : Function.Injective f := fun i k e =>
      vinj ((hfp i).symm.trans ((congrArg _ e).trans (hfp k)))
    have zind : AlgebraicIndependent ℚ fun i => sig hA (v i).1 (v i).2 := by
      have := (coords_algebraicIndependent hA).comp f finj
      convert this using 1
      exact funext fun i => (hf i).symm
    set y : (inPos D ⊕ outPos D) ⊕ Unit → HField :=
      Sum.elim (Sum.elim (fun j : inPos D => a .Y j.1) (fun j : outPos D => a .X j.1))
        (fun _ => γ) with hy
    have yind : AlgebraicIndependent ℚ y := by
      refine algebraicIndependent_of_mem_adjoin y _ zind (fun i => ?_) le_rfl
      have gen : ∀ i, y i ∈ Algebra.adjoin ℚ (Set.range y) := fun i =>
        Algebra.subset_adjoin ⟨i, rfl⟩
      have val : ∀ lab j, j < m → ∀ i, y i = a lab j →
          sig hA (pos lab j).1 (pos lab j).2 ∈ Algebra.adjoin ℚ (Set.range y) := by
        intro lab j jm i ei
        have m1 := ei ▸ gen i
        rcases two lab with h | h
        · have e : sig hA (pos lab j).1 (pos lab j).2 = a lab j := by
            rw [h, al_]
            simp only [hpos, haL, ite_true, ite_eq_left jm]
            split_ifs <;> rfl
          rw [e]; exact m1
        · have e : sig hA (pos lab j).1 (pos lab j).2 = a lab j * γ := by
            rw [h, al']
            simp only [hpos, haQ, ite_eq_right swne, ite_eq_left jm]
            rw [div_mul_cancel₀ _ γ0]
          rw [e]
          exact mul_mem m1 (gen (Sum.inr ()))
      rcases i with (j | j) | u
      · exact val .Y j.1 (inD j.1 j.2).2.1 (Sum.inl (Sum.inl j)) rfl
      · exact val .X j.1 (outD j.1 j.2).2.1 (Sum.inl (Sum.inr j)) rfl
      · exact gen (Sum.inr ())
    exact yind.comp Sum.inl Sum.inl_injective
  obtain ⟨R, R00, Rz, Rsup⟩ := exists_specialized_ratio hD hE co a head (hm ▸ top) (hm ▸ sup) ind
  rw [← hm] at Rz Rsup
  -- the specialization of the letters carrying the signals of `D` to the data
  set U0 : PowerSeries HField := mk (a .Y) with hU0d
  have U00 : constantCoeff U0 = 1 := by rw [hU0d, constantCoeff_mk, head]
  have U0i : (U0)⁻¹ * U0 = 1 := PowerSeries.inv_mul_cancel _ (U00 ▸ one_ne_zero)
  set H := mk (a .X) * U0⁻¹ with hH
  have HU : H * U0 = mk (a .X) := by rw [hH, mul_assoc, U0i, mul_one]
  set φ0 : Lambda →+* HField := (MvPolynomial.aeval (R := ℚ) fun k : ℕ+ => coeff k H).toRingHom
    with hφ0d
  have φh : ∀ k, φ0 (hPos k) = coeff k H := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h1 := congrArg constantCoeff HU
      rw [map_mul, U00, mul_one, constantCoeff_mk, head] at h1
      rw [hPos_zero, map_one, coeff_zero_eq_constantCoeff_apply, h1]
    · rw [hPos, dite_eq_left hk]
      exact MvPolynomial.aeval_X _ _
  have H0 : PowerSeries.mk (fun k => φ0 (hPos k)) = H :=
    PowerSeries.ext fun k => by rw [coeff_mk, φh]
  have inj : ∀ p ∈ MvPolynomial.supported ℚ (lettersBelow m), p ≠ 0 → φ0 p ≠ 0 := by
    intro p hp p0
    exact injective_of_ports hD (u := a .Y) (v := a .X) (head .Y) (head .X)
      (fun k hk hn => by
        refine sup .Y k hk ?_
        rcases bin D hD .Y k (by omega) with h | h
        · exact h
        exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), h⟩) hn)
      (fun k hk hmem => by
        refine sup .X k hk ?_
        have := (mem_filter.1 hmem).2
        simp only [bit, SkewRestorationClock.Words.support]
        omega) ind (fun k => coeff k H)
      (by
        have e : PowerSeries.mk (fun k => coeff k H) = H := PowerSeries.ext fun k => coeff_mk _ _
        rw [e]; exact HU) hp p0
  obtain ⟨TD⟩ := nonempty_seats hD
  obtain ⟨TE⟩ := nonempty_seats hE
  have φD : φ0 TD.properDet ≠ 0 := inj _ TD.properDet_mem TD.properDet_ne_zero
  have φE : φ0 TE.properDet ≠ 0 := by
    refine inj _ ?_ TE.properDet_ne_zero
    have h1 := TE.properDet_mem
    rwa [sE] at h1
  have conv : ∀ (w : ℕ → HField) (k : ℕ), ∑ n ∈ range (k + 1), φ0 (hPos (k - n)) * w n
      = coeff k (H * mk w) := by
    intro w k
    rw [mul_comm H, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_congr rfl fun n _ => by rw [φh, coeff_mk, mul_comm]
  have inD' : ∀ n, a .Y n = φ0 (num TD n) / φ0 TD.properDet := by
    refine specialize_input TD φ0 φD (fun k hk => ?_) (head .Y) (fun k hk hkm => ?_)
    · rcases lt_or_ge k m with h | h
      · refine sup .Y k h ?_
        rcases bin D hD .Y k (by omega) with c | c
        · exact c
        exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), c⟩) hk
      · exact top .Y k h
    · have le := mem_range.mp (mem_filter.mp hk).1
      rw [conv, ← hU0d, HU, coeff_mk]
      refine sup .X k (by omega) ?_
      have := (mem_filter.1 hk).2
      simp only [bit, SkewRestorationClock.Words.support]
      omega
  set w : ℕ → HField := fun i => if i < m then coeff i (R * U0) else 0 with hw
  have wR : ∀ i ≤ m, w i = coeff i (R * U0) := by
    intro i hi
    simp only [hw]
    split_ifs with h
    · rfl
    have : i = m := by omega
    rw [this, hU0d]
    exact (Rsup .Y m le_rfl (zm E hE sE _)).symm
  have wX : (PowerSeries.X : PowerSeries HField) ^ m ∣ mk w - R * U0 := by
    refine X_pow_dvd_iff.2 fun n hn => ?_
    rw [map_sub, coeff_mk, wR n hn.le, sub_self]
  have inE' : ∀ n, w n = φ0 (num TE n) / φ0 TE.properDet := by
    refine specialize_input TE φ0 φE (fun k hk => ?_) ?_ (fun k hk hkm => ?_)
    · simp only [hw]
      split_ifs with h
      swap
      · rfl
      rw [hU0d]
      refine Rsup .Y k h.le ?_
      rcases bin E hE .Y k (by omega) with c | c
      · exact c
      exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), c⟩) hk
    · rw [wR 0 (Nat.zero_le _), coeff_zero_eq_constantCoeff_apply, map_mul, R00, U00, one_mul]
    · have le := mem_range.mp (mem_filter.mp hk).1
      have km : k < m := by omega
      have h1 := X_pow_dvd_iff.1 (wX.mul_left H) k km
      rw [mul_sub, map_sub, sub_eq_zero] at h1
      rw [conv, h1, mul_left_comm, HU]
      refine Rsup .X k km.le ?_
      have := (mem_filter.1 hk).2
      simp only [bit, SkewRestorationClock.Words.support]
      omega
  set S0 : PowerSeries HField := mk w * U0⁻¹ with hS0d
  have hS0 : S0 * U0 = mk w := by rw [hS0d, mul_assoc, U0i, mul_one]
  have S0R : ∀ n ≤ m, coeff n S0 = coeff n R := by
    intro n hn
    have h1 : (PowerSeries.X : PowerSeries HField) ^ (m + 1) ∣ (S0 - R) * U0 := by
      refine X_pow_dvd_iff.2 fun i hi => ?_
      rw [sub_mul, hS0, map_sub, coeff_mk, wR i (by omega), sub_self]
    have h2 : U0 * U0⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (U00 ▸ one_ne_zero)
    have h3 := h1.mul_right U0⁻¹
    rw [mul_assoc, h2, mul_one] at h3
    have := X_pow_dvd_iff.1 h3 n (by omega)
    rwa [map_sub, sub_eq_zero] at this
  -- identities of `D → E` hold for the data
  have move : ∀ (P : Finset ℕ) (j : ℕ), j ≤ m →
      ∑ i ∈ P, coeff (j - i) (ratio hD hE) * sig hD l i = 0 →
      ∑ i ∈ P, coeff (j - i) R * a l i = 0 := by
    intro P j hj h
    have := specialize_identity hD hE TD TE φ0 φD φE U0 (mk w) S0
      (fun n => by rw [hU0d, coeff_mk, inD']) (fun n => by rw [coeff_mk, inE']) hS0 l P j h
    have e : ∀ (lab : Label) (i : ℕ), (match lab with
        | .X => coeff i (PowerSeries.mk (fun k => φ0 (hPos k)) * U0)
        | .Y => coeff i U0) = a lab i := by
      intro lab i
      cases lab
      · change coeff i (PowerSeries.mk (fun k => φ0 (hPos k)) * U0) = a .X i
        rw [H0, HU, coeff_mk]
      · change coeff i U0 = a .Y i
        rw [hU0d, coeff_mk]
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    rw [S0R _ (by omega)]
    have h1 := e l i
    cases l <;> (dsimp only at h1 ⊢; rw [h1])
  set uu0 : ℕ → HField := fun i => if i ∈ B then a l i else 0 with huu0
  set uu1 : ℕ → HField := fun i => if i ∈ B then 0 else a l i with huu1
  have prod : ∀ (f : ℕ → HField) (P : Finset ℕ), (∀ i ∉ P, f i = 0) → ∀ j,
      coeff j (R * mk f) = ∑ i ∈ P.filter (· ≤ j), coeff (j - i) R * f i := by
    intro f P hf j
    rw [mul_comm, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine (sum_subset (s₁ := P.filter (· ≤ j)) (s₂ := range (j + 1))
      (f := fun i => coeff i (mk f) * coeff (j - i) R) (fun i hi => ?_) (fun i hi hn =>
        ?_)).symm.trans
      (sum_congr rfl fun i _ => by rw [coeff_mk, mul_comm])
    · exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hi).2)
    · rw [mem_range] at hi
      rw [coeff_mk, hf i fun c => hn (mem_filter.2 ⟨c, by omega⟩), zero_mul]
  have Aeq : ∀ j ≤ m, j ∉ C → coeff j (R * mk uu0) = 0 := by
    intro j hj jC
    rw [prod uu0 B (fun i hi => by simp only [huu0, ite_eq_right hi])]
    refine (sum_congr rfl fun i hi => ?_).trans (move _ j hj (hsep j hj jC))
    simp only [huu0, ite_eq_left (mem_filter.1 hi).1]
  have Beq : ∀ j ∈ C, coeff j (R * mk uu1) = 0 := by
    intro j jC
    rw [prod uu1 ((range m).filter fun i => i ∉ B ∧ bit D l i = 1) (fun i hi => by
      simp only [huu1]
      split_ifs with iB
      · rfl
      rcases lt_or_ge i m with h | h
      · refine sup l i h ?_
        rcases bin D hD l i (by omega) with c | c
        · exact c
        exact absurd (mem_filter.2 ⟨mem_range.2 h, iB, c⟩) hi
      · exact top l i h)]
    refine (sum_congr rfl fun i hi => ?_).trans (move _ j (hC j jC).1.le (hrest j jC))
    simp only [huu1, ite_eq_right (mem_filter.1 (mem_filter.1 hi).1).2.1]
  have Ceq : ∀ j ≤ m, bit E l j = 0 → coeff j (R * mk uu1) = 0 := by
    intro j hj h
    have jC : j ∉ C := fun c => by
      have := (hC j c).2
      omega
    have e : mk uu1 = mk (a l) - mk uu0 := by
      ext i
      simp only [map_sub, coeff_mk, huu0, huu1]
      split_ifs <;> simp
    rw [e, mul_sub, map_sub, Rsup l j hj h, Aeq j hj jC, sub_self]
  have Deq : ∀ j ≤ m, bit E l.swap j = 0 → coeff j (R * mk aQ) = 0 := by
    intro j hj h
    rw [← al']
    exact Rsup l.swap j hj h
  -- the signals of the new pair
  have evY : ∀ t ≤ m, sig hA .Y (2 * t) = uu0 t := by
    intro t ht
    simp only [huu0]
    split_ifs with tB
    · rw [al_]
      simp only [haL, ite_eq_left (hB t tB).1, ite_eq_left tB]
    · exact zs .Y _ (by omega) (by rw [(evA t ht).1, ite_eq_right tB])
  have odX : ∀ t < m, sig hA .X (2 * t + 1) = uu1 t := by
    intro t ht
    simp only [huu1]
    split_ifs with tB
    · exact zs .X _ (by omega) (by rw [(odA t ht.le).2, ite_eq_left tB])
    · rw [al_]
      simp only [haL, ite_eq_left ht, ite_eq_right tB]
  have odY : ∀ t ≤ m, sig hA .Y (2 * t + 1) = γ * aQ t := by
    intro t ht
    rcases ht.lt_or_eq with h | rfl
    · simp only [haQ, ite_eq_left h]
      rw [mul_div_cancel₀ _ γ0]
    · simp only [haQ, ite_eq_right (lt_irrefl m), mul_zero]
      exact uA_of_le hA (by omega)
  have uu1m : uu1 m = 0 := by
    simp only [huu1, ite_eq_right mB]
    exact top l m le_rfl
  set S := expand 2 two_ne_zero R with hS
  have r00 : coeff 0 R = 1 := by rw [coeff_zero_eq_constantCoeff_apply, R00]
  have S00 : constantCoeff S = 1 := by rw [hS, constantCoeff_expand, R00]
  have val : ∀ (f : ℕ → HField) k, coeff k (S * mk f)
      = ∑ n ∈ range (k / 2 + 1), coeff n R * f (k - n * 2) := fun f k => by
    rw [hS, coeff_expand_mul_sum]
    simp only [coeff_mk]
  have prodR : ∀ (f : ℕ → HField) i, ∑ n ∈ range (i + 1), coeff n R * f (i - n)
      = coeff i (R * mk f) := by
    intro f i
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
  have cEY : ∀ i ≤ m, coeff (2 * i) (S * mk (sig hA .Y)) = coeff i (R * mk uu0) := by
    intro i hi
    rw [val, ← prodR, show 2 * i / 2 = i by omega]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    rw [show 2 * i - n * 2 = 2 * (i - n) by omega, evY _ (by omega)]
  have cOY : ∀ i ≤ m, coeff (2 * i + 1) (S * mk (sig hA .Y)) = γ * coeff i (R * mk aQ) := by
    intro i hi
    rw [val, ← prodR, show (2 * i + 1) / 2 = i by omega, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    rw [show 2 * i + 1 - n * 2 = 2 * (i - n) + 1 by omega, odY _ (by omega)]
    ring
  have cOX : ∀ i ≤ m, coeff (2 * i + 1) (S * mk (sig hA .X))
      = coeff i (R * mk uu1) + if i = m then sig hA .X (2 * m + 1) else 0 := by
    intro i hi
    rw [val, ← prodR, show (2 * i + 1) / 2 = i by omega]
    have term : ∀ n ∈ range (i + 1), coeff n R * sig hA .X (2 * i + 1 - n * 2)
        = coeff n R * uu1 (i - n)
          + if n = 0 then (if i = m then sig hA .X (2 * m + 1) else 0) else 0 := by
      intro n hn
      rw [mem_range] at hn
      rw [show 2 * i + 1 - n * 2 = 2 * (i - n) + 1 by omega]
      by_cases h : n = 0 ∧ i = m
      · obtain ⟨n0, im⟩ := h
        rw [n0, Nat.sub_zero, ite_eq_left rfl, ite_eq_left im, im, uu1m, mul_zero, zero_add,
          r00, one_mul]
      have lt : i - n < m := by
        rcases Nat.eq_zero_or_pos n with n0 | n0
        · have : i ≠ m := fun c => h ⟨n0, c⟩
          omega
        · omega
      have z : (if n = 0 then (if i = m then sig hA .X (2 * m + 1) else 0) else 0) = 0 := by
        split_ifs with x y
        · exact absurd ⟨x, y⟩ h
        all_goals rfl
      rw [z, add_zero, odX _ lt]
    rw [sum_congr rfl term, sum_add_distrib, sum_ite_eq' (range (i + 1)) 0,
      ite_eq_left (mem_range.2 (Nat.succ_pos _))]
  have low : ∀ lab, ∀ k < span A, bit A' lab k = 0 → coeff k (S * mk (sig hA lab)) = 0 := by
    intro lab k hk h0
    rw [sA] at hk
    rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have hi : i ≤ m := by omega
      cases lab
      · rw [(evA' i hi).2] at h0
        exact absurd h0 one_ne_zero
      · rw [cEY i hi]
        refine Aeq i hi fun c => ?_
        rw [(evA' i hi).1, ite_eq_left c] at h0
        exact one_ne_zero h0
    · have hi : i < m := by omega
      cases lab
      · rw [(odA' i hi.le).2] at h0
        rw [cOX i hi.le, ite_eq_right hi.ne, add_zero]
        split_ifs at h0 with c
        · exact Beq i c
        · exact Ceq i hi.le h0
      · rw [(odA' i hi.le).1] at h0
        rw [cOY i hi.le, Deq i hi.le h0, mul_zero]
  have topS : ∀ lab, coeff (span A) (S * mk (sig hA lab)) = sig hA lab (span A) := by
    intro lab
    rw [sA]
    cases lab
    · rw [cOX m le_rfl, ite_eq_left rfl, Ceq m le_rfl (zm E hE sE _), zero_add]
    · rw [cOY m le_rfl, Deq m le_rfl (zm E hE sE _), mul_zero]
      exact (uA_of_le hA (by omega)).symm
  obtain ⟨coA, hratio⟩ := coequal_of_signals hA hA' (sA.trans sA'.symm) S S00 low topS
  have even : ∀ n ≤ m, coeff (2 * n) (ratio hA hA') = coeff n R := fun n hn => by
    rw [hratio _ (by omega), hS, coeff_expand_mul]
  obtain ⟨D0, D00, D0m, hD0, -, -⟩ := exists_first_coeff_ratio hD hE co hne
  rw [← hm] at D0m
  have R0 : coeff D0 R ≠ 0 := fun c => hD0 ((Rz D0 D0m.le).1 c)
  have neA : ¬IsTranslate A A' := fun c =>
    R0 ((even D0 D0m.le).symm.trans (coeff_ratio_of_isTranslate hA hA' c (by omega)))
  have two_dvd : 2 ∣ gridDivisor hA hA' := by
    refine dvd_gridDivisor fun i hi h => ?_
    by_contra c
    rw [hratio i hi, hS, coeff_expand_of_not_dvd 2 two_ne_zero R c] at h
    exact h rfl
  have div2 : gridDivisor hA hA' = 2 := by
    obtain ⟨k, hk⟩ := two_dvd
    have : k ∣ gridDivisor hD hE := by
      refine dvd_gridDivisor fun n hn h => ?_
      rw [← hm] at hn
      rcases Nat.eq_zero_or_pos n with rfl | n0
      · exact dvd_zero _
      have nz : coeff (2 * n) (ratio hA hA') ≠ 0 := by
        rw [even n hn]
        exact fun c => h ((Rz n hn).1 c)
      have d := gridDivisor_dvd (hA := hA) (hB := hA') (i := 2 * n) (by omega) (by omega) nz
      rw [hk] at d
      exact Nat.dvd_of_mul_dvd_mul_left two_pos d
    rw [prim] at this
    rw [hk, Nat.dvd_one.1 this, mul_one]
  have ht := hgrid hN A A' hA hA' coA neA (by omega) (by rw [div2, sA]; omega)
  rw [div2] at ht
  obtain ⟨-, T, hT, hc⟩ := ht
  -- three of the four slots vary
  have vary : ∀ (lab : Label) (r i k : ℕ), r < 2 → i ≤ span A → k ≤ span A → i % 2 = r →
      k % 2 = r → bit A lab i = 1 → bit A lab k = 0 → (lab, r) ∈ T := by
    intro lab r i k hr hi hk ir kr h1 h2
    by_contra c
    obtain ⟨v, hv⟩ := hc lab r hr c
    have x := (hv i hi ir).1
    have y := (hv k hk kr).1
    cases lab <;> simp only [bit, SkewRestorationClock.Words.support, word] at h1 h2 x y <;> omega
  have t1 : ((.Y, 0) : Label × ℕ) ∈ T := by
    refine vary .Y 0 (2 * 0) (2 * m) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · rw [(evA 0 (Nat.zero_le _)).1, ite_eq_left B0]
    · rw [(evA m le_rfl).1, ite_eq_right mB]
  have t2 : ((.Y, 1) : Label × ℕ) ∈ T := by
    refine vary .Y 1 1 (2 * m + 1) (by omega) (by omega) (by omega) (by omega) (by omega) b1 ?_
    rw [(odA m le_rfl).1, zm D hD hm.symm]
  have t3 : ((.X, 1) : Label × ℕ) ∈ T := by
    refine vary .X 1 (2 * i1 + 1) (2 * m + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) ?_ ?_
    · rw [(odA i1 i1m.le).2, ite_eq_right i1B]
      exact i1l
    · rw [(odA m le_rfl).2, ite_eq_right mB, zm D hD hm.symm]
  have three : ({(.Y, 0), (.Y, 1), (.X, 1)} : Finset (Label × ℕ)) ⊆ T := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [t1, t2, t3]
  have := card_le_card three
  rw [show ({(.Y, 0), (.Y, 1), (.X, 1)} : Finset (Label × ℕ)).card = 3 by decide] at this
  omega

end SkewExistenceAyb.Grids
