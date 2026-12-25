/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Diagonals
import SkewExistenceAyb.SortForm.SortedNormalized

/-!
# The lists of a sort are constant

The end of `subsec:reverse-sort` for a sorted pair in the paper's layout.  The multiplier of the
sorted pair has the support of the ratio of its outers (`outer_support`).  When the outer arrow is
primitive, the two mixed derivatives and `lem:primitive-graph` make the two lists of every class of
donors off the selected slots one constant list (`sorted_lists_const`).
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset MvPolynomial SkewGluing SkewRestorationClock.Words
open SkewRestorationClock.Domino SkewExistenceAyb.Grids SkewExistenceAyb.Induction
open SkewExistenceAyb.Classification

/-- **The multiplier of the parents has the support of the ratio of the outers.**  `F → G` carries
the two selected slots of `D`, `D'` and is constant elsewhere. -/
theorem outer_support {F G D D' : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') {b w M : ℕ} (hb : b ≠ 0) (hw : w < b)
    (sF : span F = M * b + w) (sG : span G = M * b + w) (sD : span D = M) (sD' : span D' = M)
    (hco : cellSchur D = cellSchur D') {pY pX : Label × ℕ} (hpY : pY.2 ≤ w) (hpX : pX.2 ≤ w)
    (hne : pY ≠ pX)
    (portF : ∀ j ≤ M, bit F pY.1 (j * b + pY.2) = bit D .Y j ∧
      bit F pX.1 (j * b + pX.2) = bit D .X j)
    (portG : ∀ j ≤ M, bit G pY.1 (j * b + pY.2) = bit D' .Y j ∧
      bit G pX.1 (j * b + pX.2) = bit D' .X j)
    (off : ∀ l : Label, ∀ r < b, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * b + w, k % b = r → bit F l k = c ∧ bit G l k = c) :
    ∃ S : PowerSeries HField,
      (∀ k < M * b + w, uA hG k = coeff k (expand b hb S * mk (uA hF))) ∧
      ∀ j, coeff j S = 0 ↔ coeff j (ratio hD hD') = 0 := by
  obtain ⟨S, -, rel, -, φ, W, W', inj, SW, hW, hW'⟩ := port_quotient hF hG hD hD' hb hw sF sG sD
    sD' hco hpY hpX hne portF portG off
  -- the representations of the inputs of the outers
  set V := supported ℚ (lettersBelow (M)) with hV
  set ι := algebraMap Lambda HField with hι
  have ιinj : Function.Injective ι := IsFractionRing.injective Lambda HField
  let Rel : HField → HField → Prop := fun x y =>
    ∃ P Q : Lambda, P ∈ V ∧ Q ∈ V ∧ Q ≠ 0 ∧ x = ι P / ι Q ∧ y = φ P / φ Q
  have ι0 : ∀ Q : Lambda, Q ≠ 0 → ι Q ≠ 0 := fun Q h => (map_ne_zero_iff ι ιinj).2 h
  have sub : ∀ x y x' y', Rel x y → Rel x' y' → Rel (x - x') (y - y') := by
    rintro x y x' y' ⟨P, Q, hP, hQ, q0, rfl, rfl⟩ ⟨P', Q', hP', hQ', q0', rfl, rfl⟩
    refine ⟨P * Q' - Q * P', Q * Q', sub_mem (mul_mem hP hQ') (mul_mem hQ hP'),
      mul_mem hQ hQ', mul_ne_zero q0 q0', ?_, ?_⟩
    · rw [map_sub, map_mul, map_mul, map_mul, div_sub_div _ _ (ι0 _ q0) (ι0 _ q0')]
    · rw [map_sub, map_mul, map_mul, map_mul, div_sub_div _ _ (inj _ hQ q0) (inj _ hQ' q0')]
  have mul : ∀ x y x' y', Rel x y → Rel x' y' → Rel (x * x') (y * y') := by
    rintro x y x' y' ⟨P, Q, hP, hQ, q0, rfl, rfl⟩ ⟨P', Q', hP', hQ', q0', rfl, rfl⟩
    refine ⟨P * P', Q * Q', mul_mem hP hP', mul_mem hQ hQ', mul_ne_zero q0 q0', ?_, ?_⟩
    · rw [map_mul, map_mul, div_mul_div_comm]
    · rw [map_mul, map_mul, div_mul_div_comm]
  have zero : Rel 0 0 := ⟨0, 1, zero_mem _, one_mem _, one_ne_zero, by simp, by simp⟩
  have sum : ∀ (s : Finset (ℕ × ℕ)) (a b : ℕ × ℕ → HField), (∀ i ∈ s, Rel (a i) (b i)) →
      Rel (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
    classical
    intro s a b
    induction s using Finset.induction with
    | empty => intro _; simpa using zero
    | insert i s hi ih =>
      intro hr
      rw [sum_insert hi, sum_insert hi]
      have h1 := hr i (mem_insert_self _ _)
      have h2 := ih fun k hk => hr k (mem_insert_of_mem hk)
      have n2 := sub _ _ _ _ zero h2
      have := sub _ _ _ _ h1 n2
      simpa only [zero_sub, sub_neg_eq_add] using this
  have rep : ∀ (Q : Diagram) (hQ : IsConnectedSkew Q), span Q = M →
      ∀ j, ∃ P R : Lambda, P ∈ V ∧ R ∈ V ∧ R ≠ 0 ∧ uA hQ j = ι P / ι R := by
    intro Q hQ sQ j
    obtain ⟨T⟩ := nonempty_seats hQ
    have hVQ : supported ℚ (lettersBelow (span Q)) = V := by rw [hV, sQ]
    refine ⟨clearedNum T j, T.properDet, hVQ ▸ clearedNum_mem T j, hVQ ▸ T.properDet_mem,
      fun c => T.properDet_map_ne_zero (by rw [c, map_zero]), uA_eq_cleared hQ T j⟩
  have relW : ∀ j, Rel (uA hD j) (coeff j W) := by
    intro j
    obtain ⟨P, R, mP, mR, R0, e⟩ := rep _ hD sD j
    exact ⟨P, R, mP, mR, R0, e, hW j P R mP mR R0 e⟩
  have relW' : ∀ j, Rel (uA hD' j) (coeff j W') := by
    intro j
    obtain ⟨P, R, mP, mR, R0, e⟩ := rep _ hD' sD' j
    exact ⟨P, R, mP, mR, R0, e, hW' j P R mP mR R0 e⟩
  have W0 : constantCoeff W = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    have h1 := hW 0 1 1 (one_mem _) (one_mem _) one_ne_zero (by rw [uA_zero]; simp)
    simpa using h1
  -- the coefficients of the ratio of the outers
  have relR : ∀ j, Rel (coeff j (ratio hD hD')) (coeff j S) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      have split : ∀ (a b : PowerSeries HField), constantCoeff b = 1 →
          coeff j a = coeff j (a * b) -
            ∑ x ∈ (antidiagonal j).erase (j, 0), coeff x.1 a * coeff x.2 b := by
        intro a b hb
        have hm : (j, 0) ∈ antidiagonal j := by simp
        rw [PowerSeries.coeff_mul, ← add_sum_erase _ _ hm, coeff_zero_eq_constantCoeff_apply, hb,
          mul_one,
          add_sub_cancel_right]
      rw [split (ratio hD hD') (mk (uA hD)) (by rw [constantCoeff_mk, uA_zero]),
        split S W W0, ratio_mul, SW, coeff_mk]
      refine sub _ _ _ _ (relW' j) (sum _ _ _ fun x hx => ?_)
      rw [mem_erase, HasAntidiagonal.mem_antidiagonal] at hx
      have hlt : x.1 < j := by
        refine lt_of_le_of_ne (by omega) fun c => hx.1 (Prod.ext c ?_)
        change x.2 = 0
        omega
      refine mul _ _ _ _ (ih x.1 hlt) ?_
      rw [coeff_mk]
      exact relW x.2
  refine ⟨S, rel, fun j => ?_⟩
  obtain ⟨P, Q, mP, mQ, q0, e1, e2⟩ := relR j
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · have hP0 : P = 0 := by
      rcases div_eq_zero_iff.1 (e2.symm.trans hj) with c | c
      · by_contra n
        exact inj _ mP n c
      · exact absurd c (inj _ mQ q0)
    rw [e1, hP0, map_zero, zero_div]
  · have hP0 : P = 0 := by
      rcases div_eq_zero_iff.1 (e1.symm.trans hj) with c | c
      · exact ιinj (by rw [c, map_zero])
      · exact absurd c (ι0 _ q0)
    rw [e2, hP0, map_zero, zero_div]

/-- **The lists of the sort are constant.**

`A → B` is coequal with ratio on the `p`-grid and `D`, `E` are its sorted words, in the layout of
`staticForm_of_sort_normalized`, on a common template of pitch `f` whose outer arrow `F → G` is
primitive, nonliteral and of span `M` with `2 M ≤ N'`.  `P'` is the first period of `E^*`.  For
every class whose donor residue is not selected and whose two lists agree at the first age, the two
lists are one constant list on the `M` ages.

Conditional on three statements of the companion paper and on `OrientedBelow N'`. -/
theorem sorted_lists_const (hPitch : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N' : ℕ} (hN' : OrientedBelow N')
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
    (ages : ∀ c ∈ classes p f r₁, lastAge N f p r₂ e c < M)
    (hne' : ¬IsTranslate F G) (prim : gridDivisor hF hG = 1) (hsp : 2 * M ≤ N')
    {c : ℕ} (hc : c ∈ classes p f r₁) (unsel : (Label.Y, donorRes f p r₂ e c) ≠ pY)
    (first : classList A N f p r₁ r₂ e c 0 = classList B N f p r₁ r₂ e c 0) :
    ∀ j < M, classList A N f p r₁ r₂ e c j = classList A N f p r₁ r₂ e c 0 ∧
      classList B N f p r₁ r₂ e c j = classList A N f p r₁ r₂ e c 0 := by
  classical
  by_cases zero : ∀ j < M, classList A N f p r₁ r₂ e c j = 0 ∧
      classList B N f p r₁ r₂ e c j = 0
  · intro j hj
    rw [(zero j hj).1, (zero j hj).2, (zero 0 M0).1]
    exact ⟨rfl, rfl⟩
  have p0 : 0 < p := by omega
  have f0 : 0 < f := Nat.pos_of_ne_zero hf
  have evenf : Even f := by
    obtain ⟨m, hm⟩ := pf
    rw [hm]
    exact evenp.mul_right m
  have cls : c < f ∧ c % p = r₁ := by rwa [classes, mem_filter, mem_range] at hc
  have fM : f ≤ M * f := Nat.le_mul_of_pos_left f M0
  have dlt : donorRes f p r₂ e c < f := Nat.mod_lt _ f0
  have sD' : span D = M * f + w := sD.trans hN
  have sE' : span E = M * f + w := sE.trans hN
  have oc : Odd c := by
    have h1 := Nat.div_add_mod' c p
    rw [cls.2] at h1
    rw [← h1]
    exact (evenp.mul_left _).add_odd odd₁
  have notsel : (Label.Y, c) ≠ pY ∧ (Label.Y, c) ≠ pX := by
    constructor
    · intro h
      exact Nat.not_even_iff_odd.2 oc (by rw [show c = pY.2 from (Prod.ext_iff.1 h).2]; exact evenY)
    · intro h
      exact Nat.not_even_iff_odd.2 oc (by rw [show c = pX.2 from (Prod.ext_iff.1 h).2]; exact evenX)
  -- some list moves a bit of the class
  have some_moved : ∃ k < N, k % f = c ∧ (moved A p r₁ r₂ e k ∨ moved B p r₁ r₂ e k) := by
    by_contra h
    refine zero fun j _ => ?_
    have res : ∀ a, (a * f + c) % f = c := fun a => by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt cls.1]
    constructor
    all_goals
      rw [classList, ite_eq_right]
      rintro ⟨-, lt, mv⟩
      exact h ⟨_, lt, res _, by first | exact .inl mv | exact .inr mv⟩
  obtain ⟨k, kN, kc, mv⟩ := some_moved
  have kdec : k / f * f + c = k := kc ▸ Nat.div_add_mod' k f
  have Jd : partner p r₂ e k % f = donorRes f p r₂ e c := by
    rw [← kdec, partner_add p0 pf, Nat.add_comm, Nat.add_mul_mod_self_right]
    rfl
  -- a word with the sorted bits: the donor is occupied and the receiver residue empty
  have sorted : ∀ (C C' : Diagram), IsConnectedSkew C → span C = N → moved C p r₁ r₂ e k →
      (∀ k ≤ N, bit C' .Y k =
        if k < N ∧ k % p = r₁ then min (bit C .Y k) (bit C .Y ((k / p + e) * p + r₂))
        else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
          max (bit C .Y ((k / p - e) * p + r₁)) (bit C .Y k)
        else bit C .Y k) →
      partner p r₂ e k < N ∧ bit C' .Y (partner p r₂ e k) = 1 ∧ bit C' .Y k = 0 := by
    intro C C' hC sC m C'Y
    have hr := m.1
    have Jlt : partner p r₂ e k < N := by
      have h1 := (same (k / p)).1 (by rw [Nat.mul_comm, ← hr, Nat.div_add_mod']; exact kN)
      rwa [Nat.mul_comm] at h1
    have Jp : partner p r₂ e k % p = r₂ := by
      rw [partner, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₂p]
    have Jq : partner p r₂ e k / p = k / p + e := by
      rw [partner, Nat.add_comm, Nat.add_mul_div_right _ _ p0, Nat.div_eq_of_lt r₂p, Nat.zero_add]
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
  -- hence in `D`, `E` being equal to it off the selected slots
  obtain ⟨cd, hcd⟩ := off .Y _ dlt unsel (unselX c hc)
  obtain ⟨cc, hcc⟩ := off .Y c cls.1 notsel.1 notsel.2
  have sB : span B = N := (coequal_invariants hA hB co).1.symm.trans sA
  have both : partner p r₂ e k < N ∧ cd = 1 ∧ cc = 0 := by
    rcases mv with m | m
    · obtain ⟨Jlt, h1, h0⟩ := sorted A D hA sA m DY
      exact ⟨Jlt, by rw [← h1, (hcd _ (by omega) Jd).1],
        by rw [← h0, (hcc k (by omega) kc).1]⟩
    · obtain ⟨Jlt, h1, h0⟩ := sorted B E hB sB m EY
      exact ⟨Jlt, by rw [← h1, (hcd _ (by omega) Jd).2],
        by rw [← h0, (hcc k (by omega) kc).2]⟩
  obtain ⟨-, cd1, cc0⟩ := both
  have occ₀ : bit D .Y (donorRes f p r₂ e c) = 1 := by
    rw [(hcd _ (by omega) (Nat.mod_eq_of_lt dlt)).1, cd1]
  have nz : vA hP (turnedRes N f c) ≠ 0 := by
    have vf : turnedRes N f c < f := Nat.mod_lt _ f0
    refine signal_ne_zero_of_bit hP (l := .X) (k := turnedRes N f c) (by omega) ?_
    have cN : c ≤ N := by omega
    have Nv : (N - c) / f * f + turnedRes N f c = N - c := Nat.div_add_mod' _ _
    have res : (N - turnedRes N f c) % f = c := by
      rw [show N - turnedRes N f c = c + (N - c) / f * f by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt cls.1]
    have r : bit (rotate E) .X (turnedRes N f c) = 1 - bit E .Y (N - turnedRes N f c) := by
      rw [bit_rotate hE (by omega), sE]
      rfl
    have z : bit E .Y (N - turnedRes N f c) = 0 := by
      rw [(hcc _ (by omega) res).2, cc0]
    rw [z, sub_zero] at r
    change 1 - wordX P' (turnedRes N f c) = 1
    rw [(pre _ vf).1]
    exact r
  -- the fragment conditions of the opposed system hold for this layout
  have rX : ∀ k ≤ N, wordX (rotate E) k = bit E .Y (N - k) := fun k hk => by
    have h : bit (rotate E) .X k = 1 - bit E .Y (N - k) := by
      rw [bit_rotate hE (by omega), sE]
      rfl
    change 1 - wordX (rotate E) k = 1 - bit E .Y (N - k) at h
    omega
  have rY : ∀ k ≤ N, wordY (rotate E) k = 1 - bit E .X (N - k) := fun k hk => by
    have h : bit (rotate E) .Y k = 1 - bit E .X (N - k) := by
      rw [bit_rotate hE (by omega), sE]
      rfl
    exact h
  have sR : span (rotate E) = N := span_rotate.trans sE
  have shift : ∀ a j, a * f + j ≤ N → (N - (a * f + j)) % f = (N - j) % f := by
    intro a j h
    rw [show N - j = N - (a * f + j) + a * f by omega, Nat.add_mul_mod_self_right]
  have eX : ∀ j < f, wordX (rotate E) j = 1 → ∀ a, a * f + j < span (rotate E) →
      wordX (rotate E) (a * f + j) = 1 := by
    intro j hj h a ha
    rw [sR] at ha
    have jN : j ≤ N := by omega
    rw [rX _ ha.le]
    rw [rX _ jN] at h
    set r := (N - j) % f with hr
    have rf : r < f := Nat.mod_lt _ f0
    by_cases sel : (Label.Y, r) ≠ pY ∧ (Label.Y, r) ≠ pX
    · obtain ⟨c', hc'⟩ := off .Y r rf sel.1 sel.2
      rw [(hc' _ (by omega) (shift a j ha.le)).2]
      rwa [(hc' _ (by omega) hr.symm).2] at h
    exfalso
    have q : ∀ s : Label × ℕ, s.1 = .Y → (Label.Y, r) = s → s.2 ≤ w → N - j = M * f + s.2 := by
      intro s _ es sw
      have er : r = s.2 := (Prod.ext_iff.1 es).2
      have d := Nat.div_add_mod' (N - j) f
      rw [← hr, er] at d
      have : (N - j) / f = M := by
        rcases lt_trichotomy ((N - j) / f) M with h | h | h
        · have := Nat.mul_le_mul_right f (show (N - j) / f + 1 ≤ M by omega)
          rw [add_mul, one_mul] at this
          omega
        · exact h
        · have := Nat.mul_le_mul_right f (show M + 1 ≤ (N - j) / f by omega)
          rw [add_mul, one_mul] at this
          omega
      rw [this] at d
      omega
    have : (Label.Y, r) = pY ∨ (Label.Y, r) = pX := by
      by_contra n
      exact sel ⟨fun h => n (.inl h), fun h => n (.inr h)⟩
    rcases this with es | es
    · have h1 := (portE M le_rfl).1
      have z : bit G .Y M = 0 := by rw [← sG]; exact bit_span hG .Y
      rw [labY, z] at h1
      rw [q pY labY es hpY, h1] at h
      exact zero_ne_one h
    · have h1 := (portE M le_rfl).2
      have z : bit G .X M = 0 := by rw [← sG]; exact bit_span hG .X
      rw [labX, z] at h1
      rw [q pX labX es hpX, h1] at h
      exact zero_ne_one h
  have eY : ∀ s < f, wordY (rotate E) s = 0 → ∀ a, a * f + s ≤ span (rotate E) →
      wordY (rotate E) (a * f + s) = 0 := by
    intro s hs h a ha
    rw [sR] at ha
    have sN : s ≤ N := by omega
    rw [rY _ ha]
    rw [rY _ sN] at h
    set r := (N - s) % f with hr
    have rf : r < f := Nat.mod_lt _ f0
    have n : ∀ t : Label × ℕ, t.1 = .Y → (Label.X, r) ≠ t := fun t ht c => by
      have := (Prod.ext_iff.1 c).1
      rw [ht] at this
      exact Label.noConfusion this
    obtain ⟨c', hc'⟩ := off .X r rf (n pY labY) (n pX labX)
    rw [(hc' _ (by omega) (shift a s ha)).2]
    rwa [(hc' _ (by omega) hr.symm).2] at h
  obtain ⟨S, Γ, wAs, wBs, hs, mem, -, rel, ⟨form⟩⟩ := staticForm_of_sort_normalized hA hB hD hE
    hF hG co sA sD sE r₁p r₂p ne r₁0 r₂0 end₁ end₂ same grid DX EX DY EY evenp odd₁ even₂ pf hf
    hw hN M0 sF sG hco hpY hpX labX hne evenY evenX evenw unselX portD portE off hP sP pre eX eY
    ages hc unsel occ₀ nz
  -- the multiplier has the support of the outer ratio
  obtain ⟨S', rel', supp⟩ := outer_support hD hE hF hG hf hw sD' sE' sF sG hco hpY hpX hne portD
    portE off
  have SS : ∀ s < M, coeff s S = coeff s S' := by
    have low : ∀ m < N, coeff m (expand f hf S * mk (uA hD)) = coeff m (expand f hf S' *
        mk (uA hD)) := fun m hm => by
      rw [← rel m hm.le, rel' m (by omega)]
    have d : (X : HField⟦X⟧) ^ N ∣ (expand f hf S - expand f hf S') * mk (uA hD) := by
      rw [X_pow_dvd_iff]
      intro m hm
      rw [sub_mul, map_sub, low m hm, sub_self]
    have u : mk (uA hD) * (mk (uA hD))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_mk, uA_zero]
      exact one_ne_zero)
    have d' := d.mul_right (mk (uA hD))⁻¹
    rw [mul_assoc, u, mul_one, X_pow_dvd_iff] at d'
    intro s hs
    have : (s + 1) * f ≤ M * f := Nat.mul_le_mul_right f hs
    rw [add_mul, one_mul] at this
    have := d' (s * f) (by omega)
    rwa [map_sub, sub_eq_zero, mul_comm s f, coeff_expand_mul, coeff_expand_mul] at this
  have last : lastAge N f p r₂ e c = M - 1 := by
    have h1 : M - 1 ≤ (N - c) / f := by
      refine (Nat.le_div_iff_mul_le f0).2 ?_
      rw [Nat.sub_mul, one_mul]
      omega
    have h2 := ages c hc
    exact le_antisymm (Nat.le_sub_one_of_lt h2) (h1.trans (Nat.le_add_right _ _))
  have diag := constant_subdiagonals form.mem form.zero form.db form.jb form.dP form.jP form.dQ
    form.jQ form.dPs form.jPs form.dF form.jF form.dΦ form.jΦ form.jΦ1 form.dΦs form.jΦs1
    form.P0 form.Q0 form.Φ0
  have bin : ∀ i < M, classList A N f p r₁ r₂ e c i = 0 ∨ classList A N f p r₁ r₂ e c i = 1 := by
    intro i _
    unfold classList
    split_ifs
    exacts [.inr rfl, .inl rfl]
  refine sort_lists_const hPitch hfix hfaith hN' hF hG hco hne' prim (sF.symm ▸ hsp) (n := M)
    (.inl sF.symm) _ _ bin first fun s hsupp a ha => diag s (fun z => ?_) a (by omega)
  have sM : s < M := by omega
  rw [SS s sM] at z
  exact hsupp ((supp s).1 z)

end SkewExistenceAyb.PhaseCoords.SortForm
