-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/ZeroSecondResponse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/ZeroSecondResponse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/ZeroSecondResponse.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.TwoWindowMixed
import SkewRibbonRecognition.Charts.Bridge

/-!
# A zero mixed second response produces a source factor

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A zero mixed second response produces a
source factor" (`sec:boundary`, `ge:zero-second-response`), the passage from the equal children to
the factor of `J`.

Let `μ` be a legal type-(d) mark on `J = μ.E`, of period `r` and width `v`, and let
`Z = A ∘_μ J` for a connected outer `A` of span two.  With `v < h < r`, `L = r + v - h`,
`D = h - v`, `H = r + h`, and edits `b ∈ [L, r)`, `r + k` with `v < k ≤ h`, let `S`, `T` be
connected of span `H` with the cut identities `ge:eq:mixed-amplified-cuts`.  If `s_S = s_T`,
`|S| < n` and `Jlower` holds below `n`, then `J` has a proper legal chart of period `d ∣ r`,
`2 ≤ d < r`, width `v mod d`, improving every source chart (`zero_second_response`).

The equality `s_S = s_T` is the output of `ph:two-copy-equation` at a vanishing second response
(`ph:vanishing`); it is the hypothesis `hst`.

* `two_le_period`: a proper legal chart has period at least two.
* `restrict_root`: a full marked root on `Z` of period `d ∣ r`, `d < r`, of type ordinary, EMPTY or
  (d), restricts to a proper chart of `J` through the same full mark (`ge:eq:restrict-J`,
  `ge:eq:true-last-window`).
* `zero_second_literal`, `zero_second_charts`: the three alternatives of lower FULL on the equal
  children; `T = S` folds `J` by `ge:literal-mixed`, `T = S*` is impossible, and a chart pair goes
  through `ge:two-window` and `restrict_root`.

**Differs from the paper's route.**  The paper locates the defect at `r + s` at a genuine root
column port and then deletes it.  Here every position of `J` at a nonvariable residue of the root is
compared with `Z` directly: at the four positions `t`, `s`, `r + t`, `r + s` the root's own
periodicity carries the terminal caps of `Z` back to the values of `J`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

/-- A proper legal chart has period at least two. -/
theorem two_le_period {χ : Chart} (hχ : χ.IsProperLegal) : 2 ≤ χ.ω.period := by
  have hω := hχ.2.2.2
  by_cases hW : χ.ω.W = ∅
  · have he : χ.ω.IsLegalEmpty := ⟨hω, hW⟩
    have h1 := he.span_eq
    have h2 := two_le_span_of_two_le_card hω.1.1 hχ.2.2.1
    omega
  · have hl : χ.ω.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.2 hW⟩
    have := hl.width_lt_period
    have := hl.width_pos
    omega

section Restrict

variable {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hcd : μ.case = .d) {s t : ℤ}
  (hph : μ.IsPhases s t) {A : Diagram} (hA : IsConnectedSkew A) (hA2 : span A = 2)
include hl hcd hph hA hA2

/-- **The root restricts to `J`.**  A proper chart of `Z = A ∘_μ J` through a full legal ordinary,
EMPTY or type-(d) marked inner `K` of period `d ∣ r`, `d < r`, gives a proper chart of `J` through
the same `K`. -/
theorem restrict_root {K : MarkedInner} {AZ : Diagram} (hχZ : (Chart.mk AZ K).IsProperLegal)
    (hZc : (Chart.mk AZ K).IsChartOf (μ.compose A))
    (hcase : ¬ K.case.IsMixed ∨ K.case = .d) (hdr : K.period.toNat ∣ μ.period.toNat)
    (hdlt : K.period.toNat < μ.period.toNat) :
    ∃ B : Diagram, (Chart.mk B K).IsProperLegal ∧ (Chart.mk B K).IsChartOf μ.E := by
  have hK := hχZ.2.2.2
  have hf := two_le_period hχZ
  obtain ⟨sK, tK, hphK⟩ := hK.exists_hasPhases
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt; have hts := hw.t_lt; have hsv := hw.s_le
  have hs1 := hw.s_pos
  set r := μ.period.toNat with hrdef
  set v := μ.width with hvdef
  set d := K.period.toNat with hddef
  have hG : (d : ℤ) = K.period := period_toNat hK
  have hA2' : 2 ≤ span A := by omega
  obtain ⟨hNZ, -, -⟩ := mixed_bridge_d hl hA hcd hA2'
  rw [hA2] at hNZ
  have hNJ := span_E_nat hl
  have hJc : IsConnectedSkew μ.E := hl.isConnectedSkew_E
  -- the span of `Z` through the root
  have hNZK : ((2 * r + v : ℕ) : ℤ) = (span AZ : ℕ) * K.period + K.widthZ := by
    rw [← hNZ]
    obtain ⟨u, hu⟩ := hZc
    change μ.compose A = SkewGluing.translate u (K.compose AZ) at hu
    rw [hu, span_translate]; exact span_compose hχZ.1 hK
  have hwK : (K.width : ℤ) < K.period := hK.2.2.1.2
  obtain ⟨q, hq⟩ := hdr
  have hd2 : 2 ≤ d := by have := hf; rw [← hG] at this; exact_mod_cast this
  have hrZ : (r : ℤ) = d * q := by exact_mod_cast hq
  have hq2 : 2 ≤ q := by
    by_contra h
    have : q ≤ 1 := by omega
    have : r ≤ d := by rw [hq]; nlinarith
    omega
  set mZ := span AZ with hmZ
  have hmZq : q ≤ mZ := by
    by_contra h
    have h1 : (mZ : ℤ) + 1 ≤ q := by exact_mod_cast (show mZ + 1 ≤ q by omega)
    have h2 : ((2 * r + v : ℕ) : ℤ) = 2 * q * d + v := by rw [hq]; push_cast; ring
    rw [h2, ← hG] at hNZK
    unfold widthZ at hNZK
    nlinarith
  set mJ := mZ - q with hmJ
  have hNJK : (span μ.E : ℤ) = (mJ : ℕ) * K.period + K.widthZ := by
    have e1 : (span μ.E : ℤ) = r + v := by rw [hNJ]; push_cast; ring
    have e2 : ((mJ : ℕ) : ℤ) = mZ - q := by rw [hmJ]; push_cast [hmZq]; ring
    have e3 : ((2 * r + v : ℕ) : ℤ) = 2 * r + v := by push_cast; ring
    rw [e1, e2, ← hG]
    rw [e3, ← hG] at hNZK
    linear_combination hNZK - hrZ
  have hmJ2 : 2 ≤ mJ := by
    have h2 : ((r + v : ℕ) : ℤ) = q * d + v := by rw [hq]; push_cast; ring
    have : (span μ.E : ℤ) = q * d + v := by rw [hNJ]; exact h2
    rw [this, ← hG] at hNJK
    unfold widthZ at hNJK
    by_contra h
    have : (mJ : ℤ) ≤ 1 := by exact_mod_cast (show mJ ≤ 1 by omega)
    nlinarith
  -- the native readings
  have rowJ := native_row_J hl hcd hph
  have colJ := native_col_J hl hcd hph
  have rowZ := native_row_compose hl hcd hph hA hA2'
  have colZ := native_col_compose hl hcd hph hA hA2'
  obtain ⟨c1, c2, c3, c4⟩ := col_caps hl hcd hph hA hA2'
  rw [hA2] at c3 c4
  have hspZ : span (μ.compose A) = 2 * r + v := hNZ
  rw [hspZ] at rowZ colZ
  rw [hNJ] at rowJ colJ
  have hfpos : (0 : ℤ) < K.period := by omega
  -- the root reading of `Z` at any native position of the right residue
  have readZ : ∀ n : ℕ, n ≤ 2 * r + v → ∀ p : ℤ, 0 ≤ p → p ≤ K.period + K.width →
      p % K.period = (n : ℤ) % K.period →
      (((n : ℤ) % K.period ∉ holesB K.case sK tK → closedX (μ.compose A) n = Xw K.E p) ∧
        ((n : ℤ) % K.period ∉ holesA K.case sK tK → closedY (μ.compose A) n = Yw K.E p)) :=
    fun n hn p hp0 hp hpn => chart_native_at hχZ hZc hcase hf hphK (by rw [hspZ]; exact hn)
      hp0 hp hpn
  -- residues modulo `d` of `x` and `x + r` agree
  have hres : ∀ x : ℕ, ((x + r : ℕ) : ℤ) % K.period = (x : ℤ) % K.period := by
    intro x
    rw [← hG]; push_cast; rw [hrZ, Int.add_mul_emod_self_left]
  -- the column of `J` agrees with that of `Z` at every nonvariable position
  have colJZ : ∀ k ≤ r + v, (k : ℤ) % K.period ∉ holesA K.case sK tK →
      closedY μ.E k = closedY (μ.compose A) k := by
    intro k hk hnv
    by_cases h1 : k % r = t.toNat
    · rcases Nat.lt_or_ge k r with hkr | hkr
      · have hk : k = t.toNat := by rw [Nat.mod_eq_of_lt hkr] at h1; exact h1
        rw [hk, c1]
        rcases Nat.eq_zero_or_pos t.toNat with h0 | hpos
        · rw [h0]; exact closedY_zero _
        · rw [closedY_interior hpos (by omega)]; exact mixWords_A_t hl hcd hph hpos
      · have hk : k = r + t.toNat := by
          have := Nat.mod_add_div k r
          have hdiv : k / r = 1 := by
            apply le_antisymm
            · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
            · exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
          rw [hdiv] at this; omega
        -- `Z` reads the same native value at `r + t` and `2 r + t`
        have p0 := natPos_bounds (f := K.period) (m := (mZ : ℤ)) (k := k) hfpos
          (show (0 : ℤ) ≤ K.width by positivity)
          (by unfold widthZ at hNZK; push_cast at hNZK ⊢; linarith)
        have pm := natPos_mod (f := K.period) (m := (mZ : ℤ)) (show (0 : ℤ) ≤ k by positivity)
        have e1 := (readZ k (by omega) _ p0.1 p0.2 pm).2 hnv
        have e2 := (readZ (k + r) (by omega) _ p0.1 p0.2 (by rw [pm, hres])).2
          (by rwa [hres])
        rw [e1, ← e2, show k + r = 2 * r + t.toNat by omega, c3, hk]
        rcases Nat.eq_zero_or_pos t.toNat with h0 | hpos
        · rw [h0, add_zero, closedY_interior (by omega) (by omega)]
          have := hw.A_r
          rw [ite_eq_right (by omega)] at this
          exact_mod_cast this
        · rw [closedY_interior (by omega) (by omega)]
          have := hw.copyA t.toNat hpos (by omega)
          rw [ite_eq_right (by omega), ite_eq_left rfl, mixWords_A_t hl hcd hph hpos] at this
          push_cast at this ⊢
          linarith
    by_cases h2 : k % r = s.toNat
    · rcases Nat.lt_or_ge k r with hkr | hkr
      · have hk : k = s.toNat := by rw [Nat.mod_eq_of_lt hkr] at h2; exact h2
        rw [hk, c2, closedY_interior (by omega) (by omega)]; exact mixWords_A_s hl hcd hph
      · have hk : k = r + s.toNat := by
          have := Nat.mod_add_div k r
          have hdiv : k / r = 1 := by
            apply le_antisymm
            · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
            · exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
          rw [hdiv] at this; omega
        have p0 := natPos_bounds (f := K.period) (m := (mZ : ℤ)) (k := k) hfpos
          (show (0 : ℤ) ≤ K.width by positivity)
          (by unfold widthZ at hNZK; push_cast at hNZK ⊢; linarith)
        have pm := natPos_mod (f := K.period) (m := (mZ : ℤ)) (show (0 : ℤ) ≤ k by positivity)
        have e1 := (readZ k (by omega) _ p0.1 p0.2 pm).2 hnv
        have e2 := (readZ (k + r) (by omega) _ p0.1 p0.2 (by rw [pm, hres])).2
          (by rwa [hres])
        rw [e1, ← e2, show k + r = 2 * r + s.toNat by omega, c4, hk]
        rcases Nat.lt_or_ge s.toNat v with hlt | hge
        · rw [closedY_interior (by omega) (by omega)]
          have := hw.copyA s.toNat hs1 hlt
          rw [ite_eq_left rfl, ite_eq_right (by omega), mixWords_A_s hl hcd hph] at this
          push_cast at this ⊢
          linarith
        · rw [show r + s.toNat = span μ.E by omega]; exact closedY_span (by omega)
    rw [colJ k hk h1 h2, colZ k (by omega) h1 h2]
  -- the decoder on `J`
  have hnat : ∀ k : ℤ, 0 ≤ k → k ≤ (span μ.E : ℤ) →
      (k % K.period ∉ holesB K.case sK tK →
        Xw μ.E k = Xw K.E (natPos K.period (mJ : ℕ) k)) ∧
      (k % K.period ∉ holesA K.case sK tK →
        Yw μ.E k = Yw K.E (natPos K.period (mJ : ℕ) k)) := by
    intro k hk0 hk
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk0⟩
    have hn : n ≤ r + v := by rw [hNJ] at hk; exact_mod_cast hk
    rw [Xw_natCast, Yw_natCast]
    have p0 := natPos_bounds (f := K.period) (m := ((mJ : ℕ) : ℤ)) (k := n) hfpos
      (show (0 : ℤ) ≤ K.width by positivity)
      (by unfold widthZ at hNJK; rw [← hNJK]; exact hk)
    have pm := natPos_mod (f := K.period) (m := ((mJ : ℕ) : ℤ)) (show (0 : ℤ) ≤ n by positivity)
    have rd := readZ n (by omega) _ p0.1 p0.2 pm
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [rowJ n hn, ← rowZ n (by omega)]; exact rd.1 h
    · rw [colJZ n hn h]; exact rd.2 h
  obtain ⟨B, hB, hspB, ⟨u, hu⟩, -, -, hsz, -⟩ := decoder hK hf hphK hJc (by omega) hNJK hnat
  obtain ⟨hB2, hE2, -, -⟩ := hsz hmJ2
  exact ⟨B, ⟨hB, hB2, hE2, hK⟩, u, hu⟩

/-- On a type-(d) parent of span two, the column word does not increase under the shift `r`. -/
theorem col_shift_le : ∀ x ≤ μ.period.toNat + μ.width,
    closedY (μ.compose A) (x + μ.period.toNat) ≤ closedY (μ.compose A) x := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt; have hts := hw.t_lt; have hsv := hw.s_le
  have hA2' : 2 ≤ span A := by omega
  obtain ⟨hNZ, -, -⟩ := mixed_bridge_d hl hA hcd hA2'
  rw [hA2] at hNZ
  have hZc : IsConnectedSkew (μ.compose A) := hl.1.isConnectedSkew_compose hA
  have hbin := closedY_binary hZc
  rw [hNZ] at hbin
  have colZ := native_col_compose hl hcd hph hA hA2'
  rw [hNZ] at colZ
  obtain ⟨c1, c2, c3, c4⟩ := col_caps hl hcd hph hA hA2'
  rw [hA2] at c3 c4
  set r := μ.period.toNat
  set v := μ.width
  intro x hx
  have hxr : (x + r) % r = x % r := Nat.add_mod_right x r
  have lowpos : ∀ q, (q = t.toNat ∨ q = s.toNat) → x % r = q → x = q ∨ x = r + q := by
    intro q hq hxq
    rcases Nat.lt_or_ge x r with h1 | h1
    · left; rw [Nat.mod_eq_of_lt h1] at hxq; exact hxq
    · right
      have := Nat.mod_add_div x r
      have hdiv : x / r = 1 := by
        apply le_antisymm
        · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
        · exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      rw [hdiv, hxq] at this; omega
  by_cases ht' : x % r = t.toNat
  · rcases lowpos t.toNat (Or.inl rfl) ht' with rfl | rfl
    · rw [c1]; rcases hbin (t.toNat + r) (by omega) with h | h <;> simp [h]
    · rw [show r + t.toNat + r = 2 * r + t.toNat by omega, c3]
      rcases hbin (r + t.toNat) (by omega) with h | h <;> simp [h]
  by_cases hs' : x % r = s.toNat
  · rcases lowpos s.toNat (Or.inr rfl) hs' with rfl | rfl
    · rw [c2]; rcases hbin (s.toNat + r) (by omega) with h | h <;> simp [h]
    · rw [show r + s.toNat + r = 2 * r + s.toNat by omega, c4]
      rcases hbin (r + s.toNat) (by omega) with h | h <;> simp [h]
  rw [colZ _ (by omega) (by rwa [hxr]) (by rwa [hxr]), colZ x (by omega) ht' hs', hxr]

end Restrict

/-- The width of a chart of a period-divisor is the residue of the original width. -/
theorem width_of_divisor {μ : MarkedInner} (hl : μ.IsLegalNonempty) {χ : Chart}
    (hχ : χ.IsProperLegal) (hpar : χ.parent = μ.E) (hdvd : χ.ω.period.toNat ∣ μ.period.toNat) :
    χ.ω.width = μ.width % χ.ω.period.toNat := by
  have hK := hχ.2.2.2
  have hNJ := span_E_nat hl
  have hNK : (span μ.E : ℤ) = (span χ.D : ℤ) * χ.ω.period + χ.ω.width := by
    rw [← hpar]; exact span_compose hχ.1 hK
  have hG := period_toNat hK
  have hwK : (χ.ω.width : ℤ) < χ.ω.period := hK.2.2.1.2
  obtain ⟨q, hq⟩ := hdvd
  set d := χ.ω.period.toNat
  have h1 : μ.period.toNat + μ.width = span χ.D * d + χ.ω.width := by
    have : ((μ.period.toNat + μ.width : ℕ) : ℤ) = ((span χ.D * d + χ.ω.width : ℕ) : ℤ) := by
      rw [← hNJ, hNK, ← hG]; push_cast; ring
    exact_mod_cast this
  rw [hq] at h1
  have hwd : χ.ω.width < d := by omega
  have : μ.width % d = χ.ω.width % d := by
    have e : μ.width = span χ.D * d + χ.ω.width - d * q := by omega
    have e2 : (d * q + μ.width) % d = (span χ.D * d + χ.ω.width) % d := by rw [h1]
    rwa [Nat.mul_add_mod, Nat.mul_comm, Nat.mul_add_mod] at e2
  rw [this, Nat.mod_eq_of_lt hwd]

/-- The conclusion of `ge:zero-second-response`: an actual proper full legal chart of `J` of period
`d ∣ r`, `2 ≤ d < r`, and width `v mod d`, improving every chart of a source `V ∘_μ J`. -/
def ZeroSecondConclusion (μ : MarkedInner) : Prop :=
  ∃ χ : Chart, χ.IsProperLegal ∧ χ.parent = μ.E ∧ χ.period ∣ μ.period ∧ 2 ≤ χ.period ∧
    χ.period < μ.period ∧ χ.ω.width = μ.width % χ.ω.period.toNat ∧
    ∀ V : Diagram, IsConnectedSkew V → ¬ (Chart.mk V μ).IsSourceMinimal (μ.compose V)

/-- A proper chart of `J` of period `d ∣ r`, `d < r`, gives the conclusion. -/
theorem zero_second_finish {μ : MarkedInner} (hl : μ.IsLegalNonempty) (K : MarkedInner)
    (B : Diagram) (hB : (Chart.mk B K).IsProperLegal) (hBc : (Chart.mk B K).IsChartOf μ.E)
    (hdr : K.period.toNat ∣ μ.period.toNat) (hlt : K.period.toNat < μ.period.toNat) :
    ZeroSecondConclusion μ := by
  have hGμ : (μ.period.toNat : ℤ) = μ.period := period_toNat hl.1
  obtain ⟨χ, hχ, hpar, -, hp, -, -, -⟩ := Chart.exists_parent_eq hB hBc
  have hGK := period_toNat hB.2.2.2
  have hp' : χ.ω.period = K.period := hp
  have hdvd : χ.period ∣ μ.period := by
    change χ.ω.period ∣ μ.period
    rw [hp', ← hGK, ← hGμ]; exact Int.natCast_dvd_natCast.2 hdr
  have hlt' : χ.period < μ.period := by
    change χ.ω.period < μ.period
    rw [hp', ← hGK, ← hGμ]; exact_mod_cast hlt
  have hdr' : χ.ω.period.toNat ∣ μ.period.toNat := by rw [hp']; exact hdr
  exact ⟨χ, hχ, hpar, hdvd, two_le_period hχ, hlt', width_of_divisor hl hχ hpar hdr',
    fun V hV => aligned_finish_not_minimal hχ hl.1 hpar.symm hdvd hlt' hV⟩

section ZeroSecond

variable {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hcd : μ.case = .d)
    {A : Diagram} (hA : IsConnectedSkew A) (hA2 : span A = 2) {h k b : ℕ}
    (hvh : μ.width < h) (hhr : h < μ.period.toNat)
    (hbL : μ.period.toNat + μ.width - h ≤ b) (hbr : b < μ.period.toNat)
    (hvk : μ.width < k) (hkh : k ≤ h) {S T : Diagram}
    (hS : IsConnectedSkew S) (hT : IsConnectedSkew T)
    (hNS : span S = μ.period.toNat + h) (hNT : span T = μ.period.toNat + h)
    (cutXS : ∀ x ≤ μ.period.toNat + h, closedX S x = closedX (μ.compose A) x)
    (cutYS : ∀ x ≤ μ.period.toNat + h,
      closedY S x = closedY (μ.compose A) x - if x = μ.period.toNat + k then 1 else 0)
    (cutXT : ∀ x ≤ μ.period.toNat + h,
      closedX T x = closedX (μ.compose A) (x + (μ.period.toNat + μ.width - h)))
    (cutYT : ∀ x ≤ μ.period.toNat + h,
      closedY T x = closedY (μ.compose A) (x + (μ.period.toNat + μ.width - h)) +
        if x + (μ.period.toNat + μ.width - h) = b then 1 else 0)
include hl hcd hA hA2 hvh hhr hbL hbr hvk hkh hS hT hNS hNT cutXS cutYS cutXT cutYT

omit hkh hT in
/-- The literal alternatives of lower FULL: `T = S` folds `J` by `ge:literal-mixed`, and `T = S*`
is impossible. -/
theorem zero_second_literal (hrm : RotationMates S T) : ZeroSecondConclusion μ := by
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt
  set r := μ.period.toNat with hrdef
  set v := μ.width with hvdef
  set Z := μ.compose A with hZdef
  set H := r + h with hH
  set L := r + v - h with hLdef
  set D := h - v with hDdef
  have hGμ : (r : ℤ) = μ.period := period_toNat hl.1
  have hA2' : 2 ≤ span A := by omega
  obtain ⟨hNZ, -, hXper⟩ := mixed_bridge_d hl hA hcd hA2'
  rw [hA2] at hNZ
  have hZc : IsConnectedSkew Z := hl.1.isConnectedSkew_compose hA
  rcases hrm with ⟨u, hu⟩ | ⟨u, hu⟩
  · -- `T = S`: a nonpositive literal `L`-comparison on `Z`
    have hX : ∀ x ≤ H, closedX Z (x + L) = closedX Z x := by
      intro x hx
      have e := closedX_translate hS u (k := x) (by omega)
      rw [← hu, cutXT x hx, cutXS x hx] at e
      exact e
    have hY : ∀ x ≤ H, closedY Z (x + L) ≤ closedY Z x := by
      intro x hx
      have e := closedY_translate hS u (k := x) (by omega)
      rw [← hu, cutYT x hx, cutYS x hx] at e
      split_ifs at e <;> linarith
    obtain ⟨χ, hχ, hpar, hp, hc, hwd, hall⟩ := literal_mixed_aligned hl hcd
      (Or.inr ⟨A, hA, hA2', 0, (SkewGluing.translate_zero).symm⟩) (L := L) (H := H)
      (by omega) (by omega) (by omega) (by rw [hNZ]; omega) hX hY
    have hgr : Nat.gcd r L ∣ r := Nat.gcd_dvd_left r L
    have hglt : Nat.gcd r L < r := by
      have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right r L); omega
    have hGχ := period_toNat hχ.2.2.2
    have hpN : χ.ω.period.toNat = Nat.gcd r L := by
      have : (χ.ω.period.toNat : ℤ) = (Nat.gcd r L : ℤ) := by rw [hGχ]; exact hp
      exact_mod_cast this
    exact zero_second_finish hl χ.ω χ.D hχ
      ⟨0, by rw [SkewGluing.translate_zero]; exact hpar.symm⟩
      (by rw [hpN]; exact hgr) (by rw [hpN]; exact hglt)
  · -- `T = S*`: impossible
    exfalso
    have hSpos : 0 < span S := by omega
    have hrS := isConnectedSkew_rotate hS
    have e1 : ∀ y ≤ H, closedX T y = closedY S (H - y) := by
      intro y hy
      rw [hu, closedX_translate hrS u (by rw [span_rotate]; omega),
        closedX_rotate hS hSpos (by omega), hNS]
    have e2 : ∀ y ≤ H, closedY T y = closedX S (H - y) := by
      intro y hy
      rw [hu, closedY_translate hrS u (by rw [span_rotate]; omega),
        closedY_rotate hS hSpos (by omega), hNS]
    have a1 := e2 (b - L) (by omega)
    have a2 := e1 (H - b) (by omega)
    rw [cutYT _ (by omega), cutXS _ (by omega), show b - L + L = b by omega,
      ite_eq_left rfl] at a1
    rw [cutXT _ (by omega), cutYS _ (by omega), show H - (H - b) = b by omega,
      show H - b + L = H - (b - L) by omega, ite_eq_right (by omega)] at a2
    linarith

omit hS hT in
/-- The chart alternative of lower FULL: `S` through `K`, `T` through `K` or `K*`. -/
theorem zero_second_charts {K : MarkedInner} {DS A' : Diagram}
    (hχS' : (Chart.mk DS K).IsProperLegal) (hSc : (Chart.mk DS K).IsChartOf S)
    (hTch : ((Chart.mk A' K).IsProperLegal ∧ (Chart.mk A' K).IsChartOf T) ∨
      ((Chart.mk A' K.rotate).IsProperLegal ∧ (Chart.mk A' K.rotate).IsChartOf T)) :
    ZeroSecondConclusion μ := by
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt
  have hA2' : 2 ≤ span A := by omega
  obtain ⟨hNZ, -, hXper⟩ := mixed_bridge_d hl hA hcd hA2'
  rw [hA2] at hNZ
  have hZc : IsConnectedSkew (μ.compose A) := hl.1.isConnectedSkew_compose hA
  -- the two shifts as variables, so that no truncated subtraction stays in the context
  obtain ⟨L, hL⟩ : ∃ L, μ.period.toNat + μ.width - h = L := ⟨_, rfl⟩
  have hLe : L + h = μ.period.toNat + μ.width := by omega
  rw [hL] at hbL cutXT cutYT
  clear hL
  obtain ⟨D, hDe⟩ : ∃ D, D + μ.width = h := ⟨h - μ.width, by omega⟩
  set r := μ.period.toNat with hrdef
  set v := μ.width with hvdef
  have hKl : K.IsLegal := hχS'.2.2.2
  have hf := two_le_period hχS'
  have hGK := period_toNat hKl
  set f := K.period.toNat with hfdef
  have hf2 : 2 ≤ f := by have := hf; rw [← hGK] at this; exact_mod_cast this
  -- the chart of `S` bounds the period: `2 f ≤ H`
  have h2f : 2 * f ≤ r + h := by
    have hm2 := two_le_span_of_two_le_card hχS'.1 hχS'.2.1
    have hNSK : (span S : ℤ) = (span DS : ℤ) * K.period + K.width := by
      obtain ⟨v', hv'⟩ := hSc
      change S = SkewGluing.translate v' (K.compose DS) at hv'
      rw [hv', span_translate]; exact span_compose hχS'.1 hKl
    rw [hNS, ← hGK] at hNSK
    have : (2 * f : ℤ) ≤ (span DS : ℤ) * f := by
      have : (2 : ℤ) ≤ span DS := by exact_mod_cast hm2
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have : (0 : ℤ) ≤ K.width := by positivity
    have : ((2 * f : ℕ) : ℤ) ≤ ((r + h : ℕ) : ℤ) := by rw [hNSK]; push_cast; linarith
    exact_mod_cast this
  have hNP : span (μ.compose A) = r + h + L := by rw [hNZ]; omega
  have hneg : ∀ x ≤ r + h - D, closedX T (x + D) = closedX S x := by
    intro x hx
    have e : x + D + L = x + r := by omega
    have hxr : x + r ≤ span (μ.compose A) := by rw [hNZ]; omega
    rw [cutXT _ (by omega), cutXS _ (by omega), e]
    exact hXper x hxr
  have hα : L ≤ b ∧ b ≤ r + h := ⟨hbL, by omega⟩
  have hβ : L ≤ r + k ∧ r + k ≤ r + h := ⟨by omega, by omega⟩
  have hαβ : b ≠ r + k := by omega
  have hcov1 : f - 1 ≤ r + h - min L D := by
    rcases le_total L D with hle | hle
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right hle]; omega
  have hcov2 : Nat.gcd f (min L D) - 1 ≤ r + h - max L D := by
    rcases le_total L D with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      have := Nat.gcd_le_right (m := f) (n := L) (by omega)
      omega
    · rw [min_eq_right hle, max_eq_left hle]
      have := Nat.gcd_le_right (m := f) (n := D) (by omega)
      omega
  by_cases hmix : K.case.IsMixed
  · have hcol : ∀ x ≤ r + h - D, closedY T (x + D) ≤ closedY S x := by
      intro x hx
      have e : x + D + L = x + r := by omega
      rw [cutYT _ (by omega), cutYS _ (by omega), e,
        ite_eq_right (show x + r ≠ b by omega), ite_eq_right (show x ≠ r + k by omega)]
      have := col_shift_le hl hcd hph hA hA2 x (by omega)
      linarith
    obtain ⟨hKd, -, -, K', hK'l, hK'd, hK'p, hg2, -, -, -, ⟨AZ, hAZ, hAZc, -, -⟩, -⟩ :=
      two_window_mixed hZc hNP hNS hNT (by omega) (by omega) (by omega) hα hβ hαβ cutXS
        cutYS cutXT cutYT hneg hcol hχS' hSc hTch hmix hf hcov1 hcov2
    have hGK' := period_toNat hK'l
    have hK'N : K'.period.toNat = Nat.gcd (Nat.gcd f L) D := by
      have : (K'.period.toNat : ℤ) = (Nat.gcd (Nat.gcd f L) D : ℤ) := by rw [hGK']; exact hK'p
      exact_mod_cast this
    have hgL : Nat.gcd (Nat.gcd f L) D ∣ L := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have hgD : Nat.gcd (Nat.gcd f L) D ∣ D := Nat.gcd_dvd_right _ _
    have hgf : Nat.gcd (Nat.gcd f L) D ≤ f :=
      Nat.le_of_dvd (by omega) ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    have hrLD : r = L + D := by omega
    have hdr : K'.period.toNat ∣ r := by
      rw [hK'N, hrLD]; exact Nat.dvd_add hgL hgD
    have hdlt : K'.period.toNat < r := by rw [hK'N]; omega
    obtain ⟨B, hB, hBc⟩ := restrict_root hl hcd hph hA hA2 hAZ hAZc (Or.inr hK'd) hdr hdlt
    exact zero_second_finish hl K' B hB hBc hdr hdlt
  · obtain ⟨hfL, hfD, -, -, ⟨AZ, hAZ, hAZc, -, -⟩, -⟩ :=
      two_window_ordinary hZc hNP hNS hNT (by omega) (by omega) hα hβ hαβ cutXS cutYS cutXT
        cutYT hneg hχS' hSc hTch hmix hf hcov1 hcov2
    have hrLD : r = L + D := by omega
    have hdr : f ∣ r := by rw [hrLD]; exact Nat.dvd_add hfL hfD
    have hdlt : f < r := by omega
    obtain ⟨B, hB, hBc⟩ := restrict_root hl hcd hph hA hA2 hAZ hAZc (Or.inl hmix) hdr hdlt
    exact zero_second_finish hl K B hB hBc hdr hdlt

end ZeroSecond

/-- **`ge:zero-second-response`**, from the equal children.  Let `μ` be a legal type-(d) mark on
`J = μ.E` of period `r` and width `v`, and `Z = A ∘_μ J` for a connected outer `A` of span two.  Put
`L = r + v - h`, `D = h - v`, `H = r + h` with `v < h < r`, and let `b`, `k` satisfy `L ≤ b < r` and
`v < k ≤ h`.  Let `S`, `T` be connected of span `H` with the cut identities
`ge:eq:mixed-amplified-cuts`.  If `s_S = s_T` (the output of `ph:two-copy-equation` at a vanishing
active second response), `|S| < n` and `Jlower` holds below `n`, then `J` has an actual proper
full legal chart of period `d ∣ r`, `2 ≤ d < r`, and width `v mod d`, and no chart `V ∘_μ J` held at
the minimum is source-minimal. -/
theorem zero_second_response {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hcd : μ.case = .d)
    {A : Diagram} (hA : IsConnectedSkew A) (hA2 : span A = 2) {h k b : ℕ}
    (hvh : μ.width < h) (hhr : h < μ.period.toNat)
    (hbL : μ.period.toNat + μ.width - h ≤ b) (hbr : b < μ.period.toNat)
    (hvk : μ.width < k) (hkh : k ≤ h) {S T : Diagram}
    (hS : IsConnectedSkew S) (hT : IsConnectedSkew T)
    (hNS : span S = μ.period.toNat + h) (hNT : span T = μ.period.toNat + h)
    (cutXS : ∀ x ≤ μ.period.toNat + h, closedX S x = closedX (μ.compose A) x)
    (cutYS : ∀ x ≤ μ.period.toNat + h,
      closedY S x = closedY (μ.compose A) x - if x = μ.period.toNat + k then 1 else 0)
    (cutXT : ∀ x ≤ μ.period.toNat + h,
      closedX T x = closedX (μ.compose A) (x + (μ.period.toNat + μ.width - h)))
    (cutYT : ∀ x ≤ μ.period.toNat + h,
      closedY T x = closedY (μ.compose A) (x + (μ.period.toNat + μ.width - h)) +
        if x + (μ.period.toNat + μ.width - h) = b then 1 else 0)
    (hst : cellSchur S = cellSchur T) {n : ℕ} (hJ : SkewRibbonPeriod.JointBelow n)
    (hSn : S.card < n) : ZeroSecondConclusion μ := by
  have hmem : connectedClass (cellSchur S) T := ⟨hT, hst.symm⟩
  by_cases hrm : RotationMates S T
  · exact zero_second_literal hl hcd hA hA2 hvh hhr hbL hbr hvk hS hNS hNT cutXS cutYS
      cutXT cutYT hrm
  obtain ⟨χ, hmin, hTf⟩ := (lower_full_all hJ hS hSn).2.2 T hmem hrm
  obtain ⟨hχp, hχS, -⟩ := hmin
  obtain ⟨F', ⟨A', hA', hA'2, -, hF'⟩, u, hu⟩ := hTf
  have hKl : χ.ω.IsLegal := hχp.2.2.2
  refine zero_second_charts hl hcd hA hA2 hvh hhr hbL hbr hvk hkh hNS hNT cutXS cutYS
    cutXT cutYT (K := χ.ω) (DS := χ.D) (A' := A') hχp hχS ?_
  rcases hF' with rfl | rfl
  · exact Or.inl ⟨⟨hA', hA'2, hχp.2.2.1, hKl⟩, u, hu⟩
  · refine Or.inr ⟨⟨hA', hA'2, ?_, isLegal_rotate hKl⟩, u, hu⟩
    change 2 ≤ (SkewGluing.rotate χ.ω.E).card
    rw [Chart.card_rotate]; exact hχp.2.2.1

end SkewRibbonRecognition
