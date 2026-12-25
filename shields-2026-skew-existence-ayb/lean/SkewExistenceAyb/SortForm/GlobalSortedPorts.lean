/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.GlobalSortedExit
import SkewExistenceAyb.SortForm.UndoRepartition
import SkewExistenceAyb.Grids.LaterCase
import SkewExistenceAyb.PhaseCoords.OpposedSystem

/-!
# The two-port chart of a sorted pair

`subsec:reverse-sort` and `prop:exact-grid`. The common template of an incomparably sorted pair
at its exact divisor gives a chart with one marked inner for both words, coequal primitive
nonliteral outers, the two ports and the opposed first period. When both ports lie in the first
label at the parities of the manuscript's layout, undoing the sort shows that the exact divisor
of the sorted pair is the padded pitch.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction SkewExistenceAyb.Classification

private theorem bit_of_isTranslate {A B : Diagram} (hA : IsConnectedSkew A)
    (tr : IsTranslate A B) (l : Label) {k : ℕ} (hk : k ≤ span A) : bit B l k = bit A l k := by
  have w := words_of_isTranslate hA tr hk
  cases l
  · change 1 - wordX B k = 1 - wordX A k
    rw [w.1]
  · exact w.2

/-- The first and last letters of a connected diagram, in support labels. -/
private theorem bit_ends {F : Diagram} (hF : IsConnectedSkew F) (l : Label) :
    bit F l 0 = 1 ∧ bit F l (span F) = 0 := by
  have c := closedWord_wordX_wordY hF
  cases l
  · change 1 - wordX F 0 = 1 ∧ 1 - wordX F (span F) = 0
    rw [c.cap_zero.2, c.cap_span.2]
    decide
  · exact ⟨c.cap_zero.1, c.cap_span.1⟩

/-- A constant slot has one value at all its positions. -/
private theorem bit_of_slotConstant {A B : Diagram} {q k : ℕ} (q0 : 0 < q)
    (M0 : 0 < span A / q) {l : Label} (hk : k ≤ span A) {c : ℤ}
    (h : ∀ i ≤ horizon (span A) q (k % q),
      bit A l (q * i + k % q) = c ∧ bit B l (q * i + k % q) = c) :
    bit A l k = c ∧ bit B l k = c := by
  have dec := Nat.div_add_mod k q
  have := h (k / q) ((age_le_horizon q0 (Nat.mod_lt _ q0) M0).2 (dec.symm ▸ hk))
  rwa [dec] at this

/-- **The ports of the sorted chart.** For an incomparably sorted minimal padded pair, with `f`
the exact divisor of the sorted pair:

* there are connected coequal outers `F`, `G` of span `M`, primitive and nonliteral, with
  `2 * M ≤ N`, and two distinct port slots in the first window carrying their letters, all
  other slots at pitch `f` being fixed;
* the turned second word has a connected first period;
* each port lies over a nonconstant slot of the padded pair;
* the first values of the selected classes agree on the two words;
* if both ports are in the first label and the parities of `subsec:reverse-sort` hold, with the
  second port off the donor phases, then `f` is the padded pitch.

The last item is conditional on those layout properties of the padded realization. -/
theorem SameAgeSorted.exists_ports {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} {P : SortPadding N p C C' LF LS} {r₁ r₂ a : ℕ}
    (S : SameAgeSorted P r₁ r₂ a) (h : IsMinimal N P.A P.B P.q)
    (lt : r₂ < r₁) (r₁q : r₁ < P.q) (r₂0 : 0 < r₂) (inside : r₁ < P.F - 1 ∨ P.F ≤ r₂)
    (first : Exceeds P.A P.B P.q (horizon (span P.A) P.q r₁) r₁ r₂)
    (second : Exceeds P.A P.B P.q (horizon (span P.A) P.q r₁) r₂ r₁)
    (agree : ∀ k ≤ span P.A, k < P.q * a → ∀ l, bit P.A l k = bit P.B l k) :
    P.q ∣ gridDivisor S.hD S.hE ∧
    ∃ (F G Q : Diagram) (hF : IsConnectedSkew F) (hG : IsConnectedSkew G) (M w : ℕ)
      (pY pX : Label × ℕ),
      (IsConnectedSkew Q ∧ span Q = gridDivisor S.hD S.hE ∧
        ∀ k < gridDivisor S.hD S.hE,
          wordX Q k = wordX (rotate S.E) k ∧ wordY Q k = wordY (rotate S.E) k) ∧
      (span F = M ∧ span G = M ∧ cellSchur F = cellSchur G ∧ ¬IsTranslate F G ∧
        gridDivisor hF hG = 1 ∧ 0 < M ∧ 2 * M ≤ N) ∧
      (span P.A = M * gridDivisor S.hD S.hE + w ∧ w < gridDivisor S.hD S.hE ∧
        pY.2 ≤ w ∧ pX.2 ≤ w ∧ pY ≠ pX) ∧
      (∀ j ≤ M, bit S.D pY.1 (j * gridDivisor S.hD S.hE + pY.2) = bit F .Y j ∧
        bit S.D pX.1 (j * gridDivisor S.hD S.hE + pX.2) = bit F .X j) ∧
      (∀ j ≤ M, bit S.E pY.1 (j * gridDivisor S.hD S.hE + pY.2) = bit G .Y j ∧
        bit S.E pX.1 (j * gridDivisor S.hD S.hE + pX.2) = bit G .X j) ∧
      (∀ l : Label, ∀ r < gridDivisor S.hD S.hE, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
        ∀ k ≤ M * gridDivisor S.hD S.hE + w, k % gridDivisor S.hD S.hE = r →
          bit S.D l k = c ∧ bit S.E l k = c) ∧
      ((pY.1, pY.2 % P.q) ∈ varying P.A P.B P.q ∧
        (pX.1, pX.2 % P.q) ∈ varying P.A P.B P.q) ∧
      (∀ c ∈ classes P.q (gridDivisor S.hD S.hE) r₁,
        classList P.A (span P.A) (gridDivisor S.hD S.hE) P.q r₁ r₂ 0 c 0 =
          classList P.B (span P.A) (gridDivisor S.hD S.hE) P.q r₁ r₂ 0 c 0) ∧
      (OrientedBelow N → Even P.q → Odd r₁ → Even r₂ → pY.1 = .Y → pX.1 = .Y →
        Even pY.2 → Even pX.2 → Even w → pX.2 % P.q ≠ r₂ →
        gridDivisor S.hD S.hE = P.q) := by
  classical
  obtain ⟨qf, flag, template⟩ :=
    S.commonTemplate_of_incomparable h lt r₁q inside first second
  refine ⟨qf, ?_⟩
  set f := gridDivisor S.hD S.hE with hfdef
  have q0 := Nat.zero_lt_of_lt r₁q
  have r₂q := lt.trans r₁q
  have M0 := h.toCounterexample.blocks_pos
  have lag0 : 0 < P.q * a := by
    refine Nat.pos_of_ne_zero fun z => S.lag.differ ?_
    rw [z, uA_zero, uA_zero]
  have f0 : 0 < f := Nat.pos_of_dvd_of_pos flag lag0
  have fne : f ≠ 0 := f0.ne'
  have qlef : P.q ≤ f := Nat.le_of_dvd f0 qf
  have f2 : 2 ≤ f := le_trans h.one_lt qlef
  have flag' : f ≤ P.q * a := Nat.le_of_dvd lag0 flag
  have nonliteral : ¬IsTranslate S.D S.E := by
    intro tr
    refine S.lag.differ ?_
    have s : span S.E = span S.D := S.spanE.trans S.spanD.symm
    rw [SkewExistenceAyb.uA_congr S.hE S.hD s fun k hk => by
      have w := words_of_isTranslate S.hD tr (k := k) (by omega)
      exact ⟨w.1.symm, w.2.symm⟩]
  have coeffLag : coeff (P.q * a) (ratio S.hD S.hE) ≠ 0 := by
    intro zero
    obtain ⟨j, -, -, hj, du, dl⟩ :=
      exists_first_coeff_ratio S.hD S.hE S.coequal nonliteral
    have jlag : j = P.q * a := by
      rcases lt_trichotomy j (P.q * a) with lo | eq | hi
      · exact (du (S.lag.agree j lo)).elim
      · exact eq
      · exact (S.lag.differ (dl _ hi)).elim
    exact hj (jlag.symm ▸ zero)
  have half : 2 * (P.q * a) < span S.D :=
    eq_half S.hD S.hE S.coequal nonliteral lag0 (fun i hi => (S.lag.agree i hi).symm)
      (fun e => S.lag.differ e.symm)
  have fhalf : f ≤ span S.D / 2 := by omega
  -- the chart of the two sorted words
  obtain ⟨χ, hχ, chD, hper⟩ := template.exists_chart S.hD f2 fhalf
  obtain ⟨G, hG, sG, coFG, hχ', chE⟩ := Induction.exists_outer Cited.pitch Cited.fixedInnerMark
    Cited.faithfulComposition S.hD S.hE S.coequal hχ chD hper template
  obtain ⟨w, pY, pX, wf, -, M2, spanD, -, Fr, -, -⟩ :=
    Induction.exists_frame Cited.pitch hχ chD hper
  set F := χ.D with hFdef
  have hF : IsConnectedSkew F := hχ.1
  set M := span F with hMdef
  have hN : span P.A = M * f + w := S.spanD.symm.trans spanD
  have Mpos : 0 < M := by omega
  have spanE : span S.E = M * f + w := S.spanE.trans hN
  -- the words of the sorted pair on the chart
  have reads (W Z : Diagram) (hZ : IsConnectedSkew Z) (sZ : span Z = M)
      (tr : IsTranslate (χ.ω.compose Z) W) :
      (∀ j ≤ M, bit W pY.1 (j * f + pY.2) = bit Z .Y j ∧
        bit W pX.1 (j * f + pX.2) = bit Z .X j) ∧
      ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∀ k ≤ M * f + w, k % f = r →
        bit W l k = bit S.D l r := by
    obtain ⟨sC, hC, port, off⟩ := Fr.comp Z hZ sZ
    refine ⟨fun j hj => ?_, fun l r hr nY nX k hk hkr => ?_⟩
    · have le : ∀ x : Label × ℕ, x.2 ≤ w → j * f + x.2 ≤ span (χ.ω.compose Z) := by
        intro x hx
        have := Nat.mul_le_mul_right f hj
        omega
      exact ⟨(bit_of_isTranslate hC tr _ (le pY Fr.leY)).trans (port j hj).1,
        (bit_of_isTranslate hC tr _ (le pX Fr.leX)).trans (port j hj).2⟩
    · exact (bit_of_isTranslate hC tr _ (by omega)).trans (off l r hr nY nX k hk hkr).1
  have trD : IsTranslate (χ.ω.compose F) S.D := by
    obtain ⟨t, ht⟩ := chD
    exact ⟨t, ht⟩
  have trE : IsTranslate (χ.ω.compose G) S.E := by
    obtain ⟨t, ht⟩ := chE
    exact ⟨t, ht⟩
  have RD := reads S.D F hF hMdef.symm trD
  have RE := reads S.E G hG sG trE
  have off : ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * f + w, k % f = r → bit S.D l k = c ∧ bit S.E l k = c := fun l r hr nY nX =>
    ⟨bit S.D l r, fun k hk hkr => ⟨RD.2 l r hr nY nX k hk hkr, RE.2 l r hr nY nX k hk hkr⟩⟩
  -- the outers are nonliteral and primitive
  obtain ⟨-, T, rel, zeros, -⟩ := outers_quotient Cited.pitch Cited.faithfulComposition S.hD S.hE
    (χ' := ⟨G, χ.ω⟩) hχ hχ' rfl chD chE S.coequal hper fne
  have lagLt : P.q * a < span S.D := by omega
  have outerNe : ¬IsTranslate F G := by
    intro tr
    have sFG : span G = span F := sG
    have eq : uA hG = uA hF := SkewExistenceAyb.uA_congr hG hF sFG fun k hk => by
      have w := words_of_isTranslate hF tr (k := k) (by omega)
      exact ⟨w.1.symm, w.2.symm⟩
    have one : ratio hF hG = 1 := by
      rw [ratio, eq]
      exact PowerSeries.mul_inv_cancel _ (by
        rw [constantCoeff_mk, uA_zero]
        exact one_ne_zero)
    have ne0 : (P.q * a) / f ≠ 0 := (Nat.div_pos flag' f0).ne'
    have z : coeff ((P.q * a) / f) T = 0 := (zeros _).2 (by
      change coeff ((P.q * a) / f) (ratio hF hG) = 0
      rw [one, coeff_one, ite_eq_right ne0])
    apply coeffLag
    rw [rel _ lagLt]
    obtain ⟨n, hn⟩ := flag
    rw [hn, coeff_expand_mul]
    rwa [hn, Nat.mul_div_cancel_left _ f0] at z
  have prim : gridDivisor hF hG = 1 := by
    set d := gridDivisor hF hG with hd
    have d0 : 0 < d := by
      obtain ⟨j, j0, jM, hj, -⟩ := exists_first_coeff_ratio hF hG coFG outerNe
      exact Nat.pos_of_dvd_of_pos (gridDivisor_dvd j0 jM.le hj) j0
    have dvd : d * f ∣ f := by
      conv_rhs => rw [hfdef]
      refine dvd_gridDivisor fun k hk nz => ?_
      have below : ∀ k < span S.D, coeff k (ratio S.hD S.hE) ≠ 0 → d * f ∣ k := by
        intro k hk nz
        rw [rel k hk] at nz
        have fk : f ∣ k := by
          by_contra nd
          exact nz (coeff_expand_of_not_dvd f fne T nd)
        obtain ⟨n, rfl⟩ := fk
        rw [coeff_expand_mul] at nz
        rcases Nat.eq_zero_or_pos n with rfl | n0
        · simp
        have nM : n ≤ M := by
          by_contra! big
          have := Nat.mul_le_mul_left f (show M + 1 ≤ n by omega)
          rw [mul_add, mul_one, mul_comm f M] at this
          omega
        have dn : d ∣ n := gridDivisor_dvd n0 nM fun z => nz ((zeros n).2 z)
        rw [mul_comm d]
        exact Nat.mul_dvd_mul_left f dn
      rcases hk.lt_or_eq with lo | rfl
      · exact below k lo nz
      · by_contra nd
        exact nz (coeff_ratio_span_eq_zero S.hD S.hE S.coequal
          (Nat.mul_pos d0 f0) nd fun i hi ni => not_not.mp fun z => ni (below i hi z))
    have : d * f ∣ 1 * f := by rwa [one_mul]
    exact Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_right f0 this)
  have blocks : M ≤ span P.A / P.q := by
    rw [Nat.le_div_iff_mul_le q0]
    have := Nat.mul_le_mul_left M qlef
    omega
  have twoM : 2 * M ≤ N := le_trans (Nat.mul_le_mul_left 2 blocks) h.blocks
  -- the opposed first period
  have period : ∃ Q : Diagram, IsConnectedSkew Q ∧ span Q = f ∧
      ∀ k < f, wordX Q k = wordX (rotate S.E) k ∧ wordY Q k = wordY (rotate S.E) k := by
    have fle : f ≤ span S.E := by
      rw [spanE]
      have := Nat.le_mul_of_pos_left f Mpos
      omega
    have height := (two_positions S.hE f2 M2 wf spanE template.symm.card_variesSet_le).1.2.2.2
    refine PhaseCoords.exists_prefix (isConnectedSkew_rotate S.hE) f0 (by rwa [span_rotate]) ?_
    change heightB (rotate S.E) (f - 1) = 1
    rw [heightB_rotate S.hE (by omega), show span S.E - 1 - (f - 1) = span S.E - f by omega]
    exact height
  obtain ⟨Q, hQ, sQ, pre⟩ := period
  -- the ports lie over nonconstant slots of the padded pair
  have sB : span P.B = span P.A := P.spanB
  have portVaries (l : Label) (s : ℕ) (sw : s ≤ w)
      (head : bit S.D l s = 1) (tail : bit S.D l (M * f + s) = 0) :
      (l, s % P.q) ∈ varying P.A P.B P.q := by
    refine mem_varying.2 ⟨Nat.mod_lt _ q0, fun ⟨c, hc⟩ => ?_⟩
    have resq : (M * f + s) % P.q = s % P.q := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right qf M), zero_add,
        Nat.mod_mod]
    have le₁ : s ≤ span P.A := by omega
    have le₂ : M * f + s ≤ span P.A := by omega
    have value (k : ℕ) (hk : k ≤ span P.A) (res : k % P.q = s % P.q) :
        bit P.A l k = c ∧ bit P.B l k = c :=
      bit_of_slotConstant q0 M0 hk (fun i hi => res.symm ▸ hc i (res ▸ hi))
    by_cases operand : l = .Y ∧ (s % P.q = r₁ ∨ s % P.q = r₂)
    · obtain ⟨rfl, op⟩ := operand
      have horEq : horizon (span P.A) P.q r₂ = horizon (span P.A) P.q r₁ := by
        have shortRoom := P.shortRoom
        have fullRoom := P.fullRoom
        have width : span P.A % P.q = P.F - 1 := by
          rw [P.spanA, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have side : r₂ ≤ P.F - 1 ↔ r₁ ≤ P.F - 1 := by omega
        simp only [horizon, width, side]
      have slot (r t : ℕ) (rq : r < P.q) (ht : t ≤ horizon (span P.A) P.q r) :
          (bit P.A .Y (P.q * t + r) = 0 ∨ bit P.A .Y (P.q * t + r) = 1) ∧
          (bit P.B .Y (P.q * t + r) = 0 ∨ bit P.B .Y (P.q * t + r) = 1) := by
        have le := (age_le_horizon q0 rq M0).1 ht
        exact ⟨Grids.bit_binary h.left .Y le, Grids.bit_binary h.right .Y (sB.symm ▸ le)⟩
      have same (r t : ℕ) (rq : r < P.q) (res : s % P.q = r)
          (ht : t ≤ horizon (span P.A) P.q r) :
          bit P.A .Y (P.q * t + r) = c ∧ bit P.B .Y (P.q * t + r) = c := by
        refine value _ ((age_le_horizon q0 rq M0).1 ht) ?_
        rw [res, Nat.mul_add_mod, Nat.mod_eq_of_lt rq]
      obtain ⟨t, ht, gt⟩ := first
      obtain ⟨u, hu, gu⟩ := second
      have htr : t ≤ horizon (span P.A) P.q r₂ := horEq.symm ▸ ht
      have hur : u ≤ horizon (span P.A) P.q r₂ := horEq.symm ▸ hu
      rcases op with e | e
      · have a₁ := same r₁ t r₁q e ht
        have b₁ := same r₁ u r₁q e hu
        have a₂ := slot r₂ t r₂q htr
        have b₂ := slot r₂ u r₂q hur
        have c₁ := slot r₁ t r₁q ht
        omega
      · have a₁ := same r₂ t r₂q e htr
        have b₁ := same r₂ u r₂q e hur
        have a₂ := slot r₁ t r₁q ht
        have b₂ := slot r₁ u r₁q hu
        have c₁ := slot r₂ t r₂q htr
        omega
    · have old (k : ℕ) (hk : k ≤ span P.A) (res : k % P.q = s % P.q) :
          bit S.D l k = bit P.A l k := by
        cases l
        · exact S.DX k hk
        have n₁ : k % P.q ≠ r₁ := fun e => operand ⟨rfl, .inl (res.symm.trans e)⟩
        have n₂ : k % P.q ≠ r₂ := fun e => operand ⟨rfl, .inr (res.symm.trans e)⟩
        rw [S.DY k hk, ite_eq_right (fun e => n₁ e.2), ite_eq_right (fun e => n₂ e.2)]
      rw [old s le₁ rfl, (value s le₁ rfl).1] at head
      rw [old _ le₂ resq, (value _ le₂ resq).1] at tail
      omega
  have varY : (pY.1, pY.2 % P.q) ∈ varying P.A P.B P.q := by
    have z := (RD.1 0 (Nat.zero_le _)).1
    have e := (RD.1 M le_rfl).1
    rw [zero_mul, zero_add, (bit_ends hF .Y).1] at z
    rw [(bit_ends hF .Y).2] at e
    exact portVaries _ _ Fr.leY z e
  have varX : (pX.1, pX.2 % P.q) ∈ varying P.A P.B P.q := by
    have z := (RD.1 0 (Nat.zero_le _)).2
    have e := (RD.1 M le_rfl).2
    rw [zero_mul, zero_add, (bit_ends hF .X).1] at z
    rw [(bit_ends hF .X).2] at e
    exact portVaries _ _ Fr.leX z e
  -- the first values of the selected classes
  have firstAge : ∀ c ∈ classes P.q f r₁,
      classList P.A (span P.A) f P.q r₁ r₂ 0 c 0 =
        classList P.B (span P.A) f P.q r₁ r₂ 0 c 0 := by
    intro c hc
    have cf : c < f := mem_range.1 (mem_filter.1 hc).1
    have dlt : partner P.q r₂ 0 c < f := partner_lt_of_same_age qf r₂q cf
    have τ : partner P.q r₂ 0 c / f = 0 := Nat.div_eq_of_lt dlt
    have fN : f < span P.A := by
      have := S.lag.lt_span
      rw [S.spanD] at this
      omega
    have word (k : ℕ) (hk : k < f) : wordY P.A k = wordY P.B k :=
      agree k (by omega) (by omega) .Y
    have hm : moved P.A P.q r₁ r₂ 0 c ↔ moved P.B P.q r₁ r₂ 0 c := by
      change (c % P.q = r₁ ∧ wordY P.A c = 1 ∧ wordY P.A (partner P.q r₂ 0 c) = 0) ↔
        (c % P.q = r₁ ∧ wordY P.B c = 1 ∧ wordY P.B (partner P.q r₂ 0 c) = 0)
      rw [word c cf, word _ dlt]
    have cN : c < span P.A := cf.trans fN
    simp only [classList, τ, Nat.zero_le, Nat.sub_zero, zero_mul, zero_add, cN, true_and, hm]
  refine ⟨F, G, Q, hF, hG, M, w, pY, pX, ⟨hQ, sQ, pre⟩,
    ⟨hMdef.symm, sG, coFG, outerNe, prim, Mpos, twoM⟩, ⟨hN, wf, Fr.leY, Fr.leX, Fr.ne⟩,
    RD.1, RE.1, off, ⟨varY, varX⟩, firstAge, ?_⟩
  -- undoing the sort
  intro below evenq odd₁ even₂ labY labX evenY evenX evenw unsel
  have fullRoom := P.fullRoom
  have shortRoom := P.shortRoom
  have width : span P.A % P.q = P.F - 1 := by
    rw [P.spanA, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have end₁ : span P.A % P.q ≠ r₁ := by rw [width]; omega
  have end₂ : span P.A % P.q ≠ r₂ := by rw [width]; omega
  have same : ∀ t, P.q * t + r₁ < span P.A ↔ P.q * (t + 0) + r₂ < span P.A := by
    intro t
    rw [add_zero, P.spanA]
    have side : r₁ < P.F - 1 ↔ r₂ < P.F - 1 := by omega
    rcases lt_trichotomy t (span C / p) with lo | rfl | hi
    · have step := Nat.mul_le_mul_left P.q (show t + 1 ≤ span C / p by omega)
      rw [mul_add, mul_one] at step
      omega
    · omega
    · have step := Nat.mul_le_mul_left P.q (show span C / p + 1 ≤ t by omega)
      rw [mul_add, mul_one] at step
      omega
  have unselX : ∀ c ∈ classes P.q f r₁, (Label.Y, donorRes f P.q r₂ 0 c) ≠ pX := by
    intro c hc e
    have cf : c < f := mem_range.1 (mem_filter.1 hc).1
    have dlt : partner P.q r₂ 0 c < f := partner_lt_of_same_age qf r₂q cf
    refine unsel ?_
    rw [← (Prod.ext_iff.1 e).2]
    change (partner P.q r₂ 0 c % f) % P.q = r₂
    rw [Nat.mod_eq_of_lt dlt, partner, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt r₂q]
  have grid := sorted_pair_gridded_of_repartition below h.left h.right S.hD S.hE hF hG h.coequal
    (N := span P.A) (p := P.q) (r₁ := r₁) (r₂ := r₂) (e := 0) (f := f) (w := w) (M := M)
    rfl S.spanD S.spanE r₁q r₂q lt.ne' (r₂0.trans lt) r₂0 end₁ end₂ same
    h.toCounterexample.grid S.DX S.EX
    (fun k hk => by simpa using S.DY k hk) (fun k hk => by simpa using S.EY k hk)
    evenq odd₁ even₂ qf fne wf hN Mpos hMdef.symm sG coFG Fr.leY Fr.leX labY labX Fr.ne
    evenY evenX evenw unselX RD.1 RE.1 off hQ sQ pre outerNe prim twoM firstAge
  have fq : f ∣ P.q := by
    conv_rhs => rw [← h.divisor]
    exact dvd_gridDivisor fun j hj nz => not_not.mp fun nd => nz (grid j hj nd)
  exact Nat.dvd_antisymm fq qf

/-- **The large-exit case, up to the position of the ports.** For a minimal counterexample whose
height after the first full part is at least two, undoing the incomparable full sort settles all
layouts but two: the sorted chart has a divisor `f` strictly larger than the padded pitch, one of
its ports lies over a slot outside the two operands, and the other lies over the receiver `r₁`
of the minimum, or is the second port `pX` over the receiver `r₂` of the maximum. -/
theorem exists_port_over_operand_of_large_exit {N p : ℕ} {C C' : Diagram}
    (h : IsMinimal N C C' p) (large : 2 ≤ heightTo C (span C % p + 1))
    (below : OrientedBelow N) :
    ∃ (q : ℕ) (A B : Diagram) (LF LS : List (Option (Label × ℕ)))
      (P : SortPadding N q A B LF LS) (r₁ r₂ a : ℕ) (S : SameAgeSorted P r₁ r₂ a)
      (pY pX : Label × ℕ),
      IsMinimal N P.A P.B P.q ∧ P.q ∣ gridDivisor S.hD S.hE ∧
      gridDivisor S.hD S.hE ≠ P.q ∧ pY.1 = .Y ∧ pX.1 = .Y ∧ pY ≠ pX ∧
      (∀ l : Label, ∀ r < gridDivisor S.hD S.hE, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
        ∀ k ≤ span P.A, k % gridDivisor S.hD S.hE = r → bit S.D l k = c ∧ bit S.E l k = c) ∧
      (pY.2 % P.q = r₁ ∧ pX.2 % P.q ≠ r₁ ∧ pX.2 % P.q ≠ r₂ ∨
        (pX.2 % P.q = r₁ ∨ pX.2 % P.q = r₂) ∧ pY.2 % P.q ≠ r₁ ∧ pY.2 % P.q ≠ r₂) := by
  classical
  obtain ⟨q₁, A₁, B₁, LF, LS, P, r₁, r₂, a, S, hP, -, lt, r₁F, -, -, -, -, -, r₂0, first, second,
    agree, evenq, oF, odd₁, even₂, positions, ends, k, kN, k₁, k₂, kd⟩ :=
    exists_sorted_chart_of_large_exit h large
  have q0 := Nat.zero_lt_of_lt hP.one_lt
  have shortRoom := P.shortRoom
  have r₁q : r₁ < P.q := by omega
  have r₂q := lt.trans r₁q
  have M0 := hP.toCounterexample.blocks_pos
  obtain ⟨qf, F, G, Q, hF, hG, M, w, pY, pX, -, -, ⟨hN, wf, -, -, ne⟩, -, -, off,
    ⟨varY, varX⟩, -, undo⟩ :=
    S.exists_ports hP lt r₁q r₂0 (.inl r₁F) first second agree
  set f := gridDivisor S.hD S.hE with hf
  rw [← hN] at off
  have labY : pY.1 = .Y := (positions _ varY).1
  have labX : pX.1 = .Y := (positions _ varX).1
  have f0 : 0 < f := Nat.zero_lt_of_lt wf
  have res (n : ℕ) : n % f % P.q = n % P.q := Nat.mod_mod_of_dvd _ qf
  -- a first-label position where the sorted words differ lies on a port
  have port (n : ℕ) (nN : n ≤ span P.A) (d : bit S.D .Y n ≠ bit S.E .Y n) :
      (Label.Y, n % f) = pY ∨ (Label.Y, n % f) = pX := by
    by_contra! c
    obtain ⟨v, hv⟩ := off .Y (n % f) (Nat.mod_lt _ f0) c.1 c.2
    exact d ((hv n nN rfl).1.trans (hv n nN rfl).2.symm)
  have outD : bit S.D .Y k = bit P.A .Y k := by
    rw [S.DY k kN, ite_eq_right (fun e => k₁ e.2), ite_eq_right (fun e => k₂ e.2)]
  have outE : bit S.E .Y k = bit P.B .Y k := by
    rw [S.EY k kN, ite_eq_right (fun e => k₁ e.2), ite_eq_right (fun e => k₂ e.2)]
  have outPort := port k kN (by rw [outD, outE]; exact kd)
  -- at the padded pitch there would be three nonconstant slots on two ports
  have fq : f ≠ P.q := by
    intro e
    have mem (r : ℕ) (rq : r < P.q) (head : bit S.D .Y r = 1)
        (tail : bit S.D .Y (P.q * (span P.A / P.q) + r) = 0)
        (le : P.q * (span P.A / P.q) + r ≤ span P.A) :
        (Label.Y, r) = pY ∨ (Label.Y, r) = pX := by
      by_contra! c
      obtain ⟨v, hv⟩ := off .Y r (e.symm ▸ rq) c.1 c.2
      have rN : r ≤ span P.A := by omega
      have z := (hv r rN (by rw [e, Nat.mod_eq_of_lt rq])).1
      have t := (hv _ le (by rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt rq])).1
      omega
    have fit (r : ℕ) (rF : r < P.F - 1) : P.q * (span P.A / P.q) + r < span P.A := by
      have dv : span P.A / P.q = span A₁ / q₁ := by
        have small : P.F - 1 < P.q := by omega
        rw [P.spanA, Nat.mul_add_div q0, Nat.div_eq_of_lt small, add_zero]
      rw [dv, P.spanA]
      omega
    have part (r : ℕ) (rq : r < P.q) :
        (P.q * (span P.A / P.q) + r) % P.q = r ∧
          (P.q * (span P.A / P.q) + r) / P.q * P.q = P.q * (span P.A / P.q) :=
      ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt rq],
        by rw [Nat.mul_add_div q0, Nat.div_eq_of_lt rq, add_zero, mul_comm]⟩
    have r₂F : r₂ < P.F - 1 := lt.trans r₁F
    have e₁ := ends r₁ (.inl rfl)
    have e₂ := ends r₂ (.inr rfl)
    have m₁ : (Label.Y, r₁) = pY ∨ (Label.Y, r₁) = pX := by
      have le := fit r₁ r₁F
      refine mem r₁ r₁q ?_ ?_ le.le
      · rw [S.DY r₁ (by omega), ite_eq_left ⟨by omega, Nat.mod_eq_of_lt r₁q⟩,
          Nat.div_eq_of_lt r₁q, zero_mul, zero_add, e₁.1, e₂.1, min_self]
      · rw [S.DY _ le.le, ite_eq_left ⟨le, (part r₁ r₁q).1⟩, (part r₁ r₁q).2, e₁.2.2.1,
          e₂.2.2.1, min_self]
    have m₂ : (Label.Y, r₂) = pY ∨ (Label.Y, r₂) = pX := by
      have le := fit r₂ r₂F
      have m (n : ℕ) (hn : n % P.q = r₂) : ¬(n < span P.A ∧ n % P.q = r₁) :=
        fun c => lt.ne (hn.symm.trans c.2)
      refine mem r₂ r₂q ?_ ?_ le.le
      · rw [S.DY r₂ (by omega), ite_eq_right (m _ (Nat.mod_eq_of_lt r₂q)),
          ite_eq_left ⟨by omega, Nat.mod_eq_of_lt r₂q⟩, Nat.div_eq_of_lt r₂q, zero_mul, zero_add,
          e₁.1, e₂.1, max_self]
      · rw [S.DY _ le.le, ite_eq_right (m _ (part r₂ r₂q).1), ite_eq_left ⟨le, (part r₂ r₂q).1⟩,
          (part r₂ r₂q).2, e₁.2.2.1, e₂.2.2.1, max_self]
    have out (r : ℕ) (hr : (Label.Y, r) = (Label.Y, k % f)) : r ≠ r₁ ∧ r ≠ r₂ := by
      have er : r = k % P.q := by rw [(Prod.mk.inj hr).2, e]
      exact er ▸ ⟨k₁, k₂⟩
    have d₁₂ : (Label.Y, r₁) ≠ (Label.Y, r₂) := fun c => lt.ne' (Prod.mk.inj c).2
    rcases outPort with o | o <;> rcases m₁ with m₁ | m₁ <;> rcases m₂ with m₂ | m₂
    all_goals first
      | exact d₁₂ (m₁.trans m₂.symm)
      | exact (out r₁ (m₁.trans o.symm)).1 rfl
      | exact (out r₂ (m₂.trans o.symm)).2 rfl
  refine ⟨q₁, A₁, B₁, LF, LS, P, r₁, r₂, a, S, pY, pX, hP, qf, fq, labY, labX, ne, off, ?_⟩
  -- otherwise the parities of the layout hold and the sort can be undone
  by_contra bad
  have outside : (pY.2 % P.q ≠ r₁ ∧ pY.2 % P.q ≠ r₂) ∨
      (pX.2 % P.q ≠ r₁ ∧ pX.2 % P.q ≠ r₂) := by
    rcases outPort with o | o
    · rw [← o]
      exact .inl (by simpa only [res] using And.intro k₁ k₂)
    · rw [← o]
      exact .inr (by simpa only [res] using And.intro k₁ k₂)
  have nY : pY.2 % P.q ≠ r₁ := by omega
  have nX : pX.2 % P.q ≠ r₁ := by omega
  have nX₂ : pX.2 % P.q ≠ r₂ := by omega
  have qm := Nat.even_iff.1 evenq
  have two : 2 ∣ P.q := Nat.dvd_of_mod_eq_zero qm
  have parity (n : ℕ) (hn : Even (n % P.q)) : Even n := by
    rw [Nat.even_iff, ← Nat.mod_mod_of_dvd n two]
    exact Nat.even_iff.1 hn
  have evenw : Even w := by
    have Fm := Nat.odd_iff.1 oF
    have sw : span P.A % 2 = w % 2 := by
      have two' : 2 ∣ M * f := dvd_mul_of_dvd_right (two.trans qf) M
      rw [hN, Nat.add_mod, Nat.mod_eq_zero_of_dvd two', zero_add, Nat.mod_mod]
    have sq : span P.A % 2 = 0 := by
      have two' : 2 ∣ P.q * (span A₁ / q₁) := dvd_mul_of_dvd_left two _
      rw [P.spanA, Nat.add_mod, Nat.mod_eq_zero_of_dvd two', zero_add, Nat.mod_mod]
      omega
    exact Nat.even_iff.2 (sw.symm.trans sq)
  exact fq (undo below evenq odd₁ even₂ labY labX (parity _ ((positions _ varY).2 nY))
    (parity _ ((positions _ varX).2 nX)) evenw nX₂)

end SkewExistenceAyb.PhaseCoords.SortForm
