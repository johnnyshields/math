-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/LineInflation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/LineInflation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/LineInflation.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.LineFiner
import SkewRibbonRecognition.BoundaryApp.UpperCharges
import SkewRibbonRecognition.Endpoints.CellWords
import SkewRibbonPeriod.LocalData
import SkewRibbonPeriod.Core.LastWindow
import SkewGluing.OrdinaryFold.Compose
import SkewGluing.RowInner

/-!
# Row inflation of a whole parent

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`, the case `g = gcd (r, Q) > 1`).

`WordResidue F g v` says that every row flag of `F` is `≡ v` and every column flag `≡ 0` modulo
`g`, and that the span of `F` is `≡ v`.

* `compose_wordResidue`: if the inner `E` of a legal mark `ω` of period `Q` and width `w < r`
  carries the residues modulo `r`, with `r ∤ Q`, then the composite with a domino carries them
  modulo every common divisor `g` of `r` and `Q`.  The upper bits of `E` vanish on `[1, w]`
  (translation by `Q` would move a nonzero bit onto a second residue), which excludes the cases
  (b), (c), (d) and forces the contact `t = 0` in case (a); the remaining exceptional bit sits at
  `Q + s`, a row flag of `E` by the exact upper charge `B_{Q+s} = B_s + 1`, or at `S`.
* `hasResidue_of_wordResidue`: the residues of the flags give the residues of the row lengths and
  of the overlaps minus one, so a diagram with at least two rows is the composite of the row mark
  `Row_{g+t}` (`exists_rowMark_compose_of_hasResidue`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.MarkedInner

/-- Every row flag of `F` is `≡ v` and every column flag `≡ 0` modulo `g`, and the span of `F`
is `≡ v`. -/
def WordResidue (F : Diagram) (g v : ℤ) : Prop :=
  (∀ k : ℤ, 1 ≤ k → k < span F → wordB F k ≠ 0 → g ∣ k - v) ∧
    (∀ k : ℤ, 1 ≤ k → k < span F → wordA F k ≠ 0 → g ∣ k) ∧ g ∣ (span F : ℤ) - v

theorem WordResidue.mono {F : Diagram} {g r v : ℤ} (h : WordResidue F r v) (hg : g ∣ r) :
    WordResidue F g v :=
  ⟨fun k h1 h2 h3 => hg.trans (h.1 k h1 h2 h3), fun k h1 h2 h3 => hg.trans (h.2.1 k h1 h2 h3),
    hg.trans h.2.2⟩

/-- The beta lists of a diagram with the residues: `ξ_i ≡ v` and `ζ_i ≡ 0`. -/
theorem beta_residue_of_wordResidue {F : Diagram} (hF : IsConnectedSkew F) {g v : ℤ}
    (h : WordResidue F g v) (i : Fin ((cellProfile F).1 + 1)) :
    g ∣ (cellProfile F).2.xi i - v ∧ g ∣ (cellProfile F).2.zeta i := by
  classical
  obtain ⟨u, hu⟩ := hF.exists_translate_cells
  set P := (cellProfile F).2 with hP
  have hPc : IsConnectedSkew P.cells := P.isConnectedSkew_cells
  have hsp : (span F : ℤ) = P.xi 0 := by
    rw [congrArg span hu, span_translate, Profile.span_cells]
  have hwB : ∀ k, 1 ≤ k → k < P.xi 0 → wordB F k = wordB P.cells k := fun k h1 h2 => by
    rw [congrArg (fun D => wordB D k) hu]
    exact wordB_translate hPc u h1 (by rw [Profile.span_cells]; exact h2)
  have hwA : ∀ k, 1 ≤ k → k < P.xi 0 → wordA F k = wordA P.cells k := fun k h1 h2 => by
    rw [congrArg (fun D => wordA D k) hu]
    exact wordA_translate hPc u h1 (by rw [Profile.span_cells]; exact h2)
  constructor
  · by_cases hi : i = 0
    · rw [hi, ← hsp]; exact h.2.2
    · have hlt : P.xi i < P.xi 0 := P.xi_strictAnti (Fin.pos_iff_ne_zero.mpr hi)
      have h1 : 1 ≤ P.xi i := P.xi_pos i
      refine h.1 _ h1 (by omega) ?_
      rw [hwB _ h1 hlt, Endpoints.wordB_cells P h1 hlt]
      simp
  · by_cases hi : i = Fin.last _
    · rw [hi, P.zeta_last]; exact dvd_zero g
    · have hpos : 0 < P.zeta i := by
        rw [← P.zeta_last]
        exact P.zeta_strictAnti (lt_of_le_of_ne (Fin.le_last i) hi)
      have hxi : P.zeta i < P.xi i := by have := P.xi_sub_zeta i; have := P.r_pos i; omega
      have hx0 : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
      refine h.2.1 _ hpos (by omega) ?_
      rw [hwA _ hpos (by omega), Endpoints.wordA_cells P hpos (by omega)]
      simp

theorem natMod_eq_of_dvd {a w q : ℕ} (hw : w < q) (h : (q : ℤ) ∣ (a : ℤ) - w) : a % q = w := by
  have hq : (0 : ℤ) < q := by omega
  have e : ((a : ℤ) % q) = (w : ℤ) % q := ((Int.modEq_iff_dvd).mpr h).symm
  rw [Int.emod_eq_of_lt (a := (w : ℤ)) (by omega) (by exact_mod_cast hw)] at e
  exact_mod_cast (Int.natCast_mod a q).trans e

/-- **The residues of the flags give `HasResidue`.** -/
theorem hasResidue_of_wordResidue {F : Diagram} (hF : IsConnectedSkew F) (s : RowShift)
    (h : WordResidue F s.q s.w) : (cellProfile F).2.HasResidue s := by
  set P := (cellProfile F).2 with hP
  have hb := beta_residue_of_wordResidue hF h
  refine ⟨fun i => natMod_eq_of_dvd s.w_lt_q ?_, fun j => natMod_eq_of_dvd s.w_lt_q ?_⟩
  · have e : ((P.r i : ℕ) : ℤ) - s.w = (P.xi i - s.w) - P.zeta i := by
      rw [← P.xi_sub_zeta i]; ring
    rw [e]; exact dvd_sub (hb i).1 (hb i).2
  · have e : ((P.g j : ℕ) : ℤ) - s.w = (P.xi j.succ - s.w) - P.zeta j.castSucc := by
      rw [← P.xi_succ_sub_zeta_castSucc j]; ring
    rw [e]; exact dvd_sub (hb j.succ).1 (hb j.castSucc).2

/-! ### Flags of a periodic word -/

section Chains

variable {f : ℤ → ℤ} {L p : ℕ} {S : Finset ℤ}

/-- Down a residue class off the holes, a periodic word is constant. -/
theorem periodExcept_down (hp : PeriodWords.PeriodExcept L p S f) {ρ : ℤ}
    (hρ1 : 1 ≤ ρ) (hρp : ρ < p) (hρS : ρ ∉ S) :
    ∀ n : ℕ, ρ + n * p ≤ L → f (ρ + n * p) = f ρ := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have hx : ρ + n * p ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - p) := by
      rw [Finset.mem_Icc]; push_cast at hn; constructor <;> nlinarith
    have hmod : (ρ + n * p) % (p : ℤ) = ρ := by
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hρp]
    have e := hp _ hx (by rw [hmod]; exact hρS)
    have e2 : ρ + n * p + p = ρ + ((n + 1 : ℕ) : ℤ) * p := by push_cast; ring
    rw [e2] at e
    rw [← e]
    exact ih (by push_cast at hn ⊢; nlinarith)

/-- **The residues of the flags of a periodic word.**  If a word `f` on `1, …, L` has period `p`
off the holes `S`, then every nonzero position has residue `c` modulo `g ∣ p` once the first `p - 1`
positions, the last `p - 1` positions and the holes do. -/
theorem dvd_of_periodExcept (hp : PeriodWords.PeriodExcept L p S f) (hp0 : 0 < p) {g c : ℤ}
    (hgp : g ∣ (p : ℤ))
    (hS : ∀ k : ℤ, 1 ≤ k → k ≤ L → k % p ∈ S → g ∣ k - c)
    (hfirst : ∀ k : ℤ, 1 ≤ k → k < p → f k ≠ 0 → g ∣ k - c)
    (htop : ∀ k : ℤ, (L : ℤ) - p + 1 < k → k ≤ L → f k ≠ 0 → g ∣ k - c)
    (hres : (0 : ℤ) ∉ S → ((L : ℤ) + 1) % p ≠ 0) :
    ∀ k : ℤ, 1 ≤ k → k ≤ L → f k ≠ 0 → g ∣ k - c := by
  intro k hk1 hkL hfk
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp0
  set ρ := k % (p : ℤ) with hρ
  have hρ0 : 0 ≤ ρ := Int.emod_nonneg _ hpZ.ne'
  have hρp : ρ < p := Int.emod_lt_of_pos _ hpZ
  have hk : k = ρ + (k / p) * p := by rw [hρ]; have := Int.emod_add_mul_ediv k (p : ℤ); linarith
  have hq0 : 0 ≤ k / p := Int.ediv_nonneg (by omega) hpZ.le
  by_cases hS' : ρ ∈ S
  · exact hS k hk1 hkL hS'
  by_cases hρz : ρ = 0
  · -- climb the class of zero to the last window
    have hres' := hres (hρz ▸ hS')
    suffices h : ∀ n : ℕ, ∀ k : ℤ, ((L : ℤ) - k).toNat = n → 1 ≤ k → k ≤ L → k % p = 0 →
        f k ≠ 0 → g ∣ k - c from h _ k rfl hk1 hkL (hρz ▸ hρ.symm) hfk
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hn hk1 hkL hk0 hfk
      by_cases hup : k + p ≤ L
      · have hx : k ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - p) := by
          rw [Finset.mem_Icc]; constructor <;> omega
        have e := hp k hx (by rw [hk0]; exact hρz ▸ hS')
        have h' := ih ((L : ℤ) - (k + p)).toNat (by omega) (k + p) rfl (by omega) hup
          (by rw [Int.add_emod_right]; exact hk0) (by rw [← e]; exact hfk)
        have : k - c = (k + p - c) - p := by ring
        rw [this]; exact dvd_sub h' hgp
      · apply htop k _ hkL hfk
        by_contra hlo
        have hk' : k = (L : ℤ) - p + 1 := by omega
        apply hres'
        have : (L : ℤ) + 1 = k + p := by omega
        rw [this, Int.add_emod_right, hk0]
  · have hρ1 : 1 ≤ ρ := by omega
    have e := periodExcept_down hp hρ1 hρp hS' (k / p).toNat
      (by rw [Int.toNat_of_nonneg hq0, ← hk]; exact hkL)
    rw [Int.toNat_of_nonneg hq0, ← hk] at e
    have h := hfirst ρ hρ1 hρp (by rw [← e]; exact hfk)
    have : k - c = (ρ - c) + (k / p) * p := by linarith [hk]
    rw [this]; exact dvd_add h (dvd_mul_of_dvd_right hgp _)

end Chains

/-! ### The composite with an upper mark -/

section Compose

variable {ω : MarkedInner} {D : Diagram}

/-- **The residues pass to the composite.**  If the inner `E` of a legal mark `ω` of period `Q`
and width `w < r` has its row flags `≡ v` and column flags `≡ 0` modulo `r`, and `r ∤ Q`, then the
composite `ω ∘ D` has these residues modulo every common divisor `g` of `r` and `Q`. -/
theorem compose_wordResidue (hω : ω.IsLegal) (hD : IsConnectedSkew D) {r v g : ℤ}
    (hE : WordResidue ω.E r v) (hwr : ω.widthZ < r) (hnd : ¬ r ∣ ω.period) (hgr : g ∣ r)
    (hgQ : g ∣ ω.period) : WordResidue (ω.compose D) g v := by
  have hq := hω.period_pos
  have hqn := hω.period_toNat_cast
  have hw0 : 0 ≤ ω.widthZ := by unfold MarkedInner.widthZ; positivity
  have hspE : (span ω.E : ℤ) = ω.period + ω.widthZ := hω.1.span_eq
  have hspF : (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.widthZ :=
    span_compose hD hω
  have hD1 : (1 : ℤ) ≤ span D := by
    have := span_eq_of_isConnectedSkew hD
    have := minContent_le (maxContent_mem hD.2.1); omega
  have hFv : g ∣ (span (ω.compose D) : ℤ) - v := by
    have h1 : g ∣ (span ω.E : ℤ) - v := hgr.trans hE.2.2
    have : (span (ω.compose D) : ℤ) - v = ((span ω.E : ℤ) - v) + ((span D : ℤ) - 1) * ω.period := by
      rw [hspF, hspE]; ring
    rw [this]; exact dvd_add h1 (dvd_mul_of_dvd_right hgQ _)
  -- the first and the last windows
  have firstA : ∀ k : ℤ, 1 ≤ k → k < ω.period → wordA (ω.compose D) k = wordA ω.E k :=
    fun k h1 h2 => hω.wordA_compose_first hD h1 (by omega)
  have firstB : ∀ k : ℤ, 1 ≤ k → k < ω.period → wordB (ω.compose D) k = wordB ω.E k :=
    fun k h1 h2 => hω.wordB_compose_first hD h1 (by omega)
  have lastA : ∀ k : ℤ, ω.widthZ + 1 ≤ k → k ≤ ω.period + ω.widthZ - 1 →
      wordA (ω.compose D) (((span D : ℤ) - 1) * ω.period + k) = wordA ω.E k :=
    fun k h1 h2 => SkewRibbonPeriod.wordA_compose_last hω hD h1 h2
  have lastB : ∀ k : ℤ, ω.widthZ + 1 ≤ k → k ≤ ω.period + ω.widthZ - 1 →
      wordB (ω.compose D) (((span D : ℤ) - 1) * ω.period + k) = wordB ω.E k :=
    fun k h1 h2 => SkewRibbonPeriod.wordB_compose_last hω hD h1 h2
  have EA : ∀ k : ℤ, 1 ≤ k → k < span ω.E → wordA ω.E k ≠ 0 → r ∣ k := hE.2.1
  have EB : ∀ k : ℤ, 1 ≤ k → k < span ω.E → wordB ω.E k ≠ 0 → r ∣ k - v := hE.1
  -- the windows, read modulo `g`
  have hfirstA : ∀ k : ℤ, 1 ≤ k → k < ((ω.period.toNat : ℕ) : ℤ) →
      wordA (ω.compose D) k ≠ 0 → g ∣ k - 0 := fun k h1 h2 h3 => by
    rw [hqn] at h2; rw [sub_zero]
    exact hgr.trans (EA k h1 (by omega) (by rwa [← firstA k h1 h2]))
  have hfirstB : ∀ k : ℤ, 1 ≤ k → k < ((ω.period.toNat : ℕ) : ℤ) →
      wordB (ω.compose D) k ≠ 0 → g ∣ k - v := fun k h1 h2 h3 => by
    rw [hqn] at h2
    exact hgr.trans (EB k h1 (by omega) (by rwa [← firstB k h1 h2]))
  have hL : (((span (ω.compose D) - 1 : ℕ) : ℤ)) = (span (ω.compose D) : ℤ) - 1 := by
    have : 1 ≤ span (ω.compose D) := by
      have : (1 : ℤ) ≤ span (ω.compose D) := by rw [hspF]; nlinarith
      omega
    push_cast [this]; ring
  have htopA : ∀ k : ℤ, ((span (ω.compose D) - 1 : ℕ) : ℤ) - ((ω.period.toNat : ℕ) : ℤ) + 1 < k →
      k ≤ ((span (ω.compose D) - 1 : ℕ) : ℤ) → wordA (ω.compose D) k ≠ 0 → g ∣ k - 0 := by
    intro k h1 h2 h3
    rw [hL, hqn, hspF] at h1
    rw [hL, hspF] at h2
    set k' := k - ((span D : ℤ) - 1) * ω.period with hk'
    have ek : k = ((span D : ℤ) - 1) * ω.period + k' := by rw [hk']; ring
    rw [ek, lastA k' (by nlinarith) (by nlinarith)] at h3
    have := EA k' (by nlinarith) (by rw [hspE]; nlinarith) h3
    rw [sub_zero, ek]
    exact dvd_add (dvd_mul_of_dvd_right hgQ _) (hgr.trans this)
  have htopB : ∀ k : ℤ, ((span (ω.compose D) - 1 : ℕ) : ℤ) - ((ω.period.toNat : ℕ) : ℤ) + 1 < k →
      k ≤ ((span (ω.compose D) - 1 : ℕ) : ℤ) → wordB (ω.compose D) k ≠ 0 → g ∣ k - v := by
    intro k h1 h2 h3
    rw [hL, hqn, hspF] at h1
    rw [hL, hspF] at h2
    set k' := k - ((span D : ℤ) - 1) * ω.period with hk'
    have ek : k = ((span D : ℤ) - 1) * ω.period + k' := by rw [hk']; ring
    rw [ek, lastB k' (by nlinarith) (by nlinarith)] at h3
    have := EB k' (by nlinarith) (by rw [hspE]; nlinarith) h3
    have e2 : k - v = ((span D : ℤ) - 1) * ω.period + (k' - v) := by rw [ek]; ring
    rw [e2]
    exact dvd_add (dvd_mul_of_dvd_right hgQ _) (hgr.trans this)
  have hmodQ : ∀ k a : ℤ, k % ((ω.period.toNat : ℕ) : ℤ) = a → g ∣ k - a := by
    intro k a h
    rw [hqn] at h
    have : k - a = ω.period * (k / ω.period) := by
      rw [← h]; have := Int.emod_add_mul_ediv k ω.period; linarith
    rw [this]; exact dvd_mul_of_dvd_left hgQ _
  have hgp : g ∣ ((ω.period.toNat : ℕ) : ℤ) := by rw [hqn]; exact hgQ
  have hLF : ∀ k : ℤ, k < span (ω.compose D) → k ≤ ((span (ω.compose D) - 1 : ℕ) : ℤ) :=
    fun k hk => by rw [hL]; omega
  by_cases hW : ω.W = ∅
  · have hl : ω.IsLegalEmpty := ⟨hω, hW⟩
    have hw : ω.widthZ = 0 := by
      unfold MarkedInner.widthZ; rw [MarkedInner.width_eq_zero_of_eq_empty hW]; rfl
    have hv : g ∣ v := by
      have e : v = (span D : ℤ) * ω.period - ((span (ω.compose D) : ℤ) - v) := by
        rw [hspF, hw]; ring
      rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hgQ _) hFv
    have hnot : ∀ (P : Prop), ((0 : ℤ) ∉ ({0} : Finset ℤ)) → P :=
      fun _ h => absurd (Finset.mem_singleton_self _) h
    refine ⟨fun k h1 h2 h3 => ?_, fun k h1 h2 h3 => ?_, hFv⟩
    · refine dvd_of_periodExcept (hl.periodExcept hD).2 (by omega) hgp (fun k _ _ hk => ?_)
        hfirstB htopB (hnot _) k h1 (hLF k h2) h3
      have h0 := hmodQ k 0 (Finset.mem_singleton.mp hk)
      have : k - v = (k - 0) - v := by ring
      rw [this]; exact dvd_sub h0 hv
    · have := dvd_of_periodExcept (hl.periodExcept hD).1 (by omega) hgp
        (fun k _ _ hk => hmodQ k 0 (Finset.mem_singleton.mp hk)) hfirstA htopA (hnot _) k h1
        (hLF k h2) h3
      simpa using this
  · have hl : ω.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.mpr hW⟩
    obtain ⟨s, t, hph⟩ := hl.exists_phases
    have hw1 := hl.width_pos
    have hwq := hl.width_lt_period
    have hcaps := SkewRibbonPeriod.local_data_words hl hD hph
    obtain ⟨hs1, hsw, ht0, htw, -, -⟩ := hph
    have noA : ∀ k : ℤ, 1 ≤ k → k ≤ ω.widthZ → wordA (ω.compose D) k ≠ 1 := by
      intro k h1 h2 h
      have hd := EA k h1 (by omega) (by rw [← firstA k h1 (by omega), h]; norm_num)
      have := Int.le_of_dvd (by omega) hd
      omega
    have hca : ω.case = .a := by
      cases hc : ω.case
      · rfl
      · exact absurd (hcaps.2.2.1 hc).2.1 (noA s hs1 hsw)
      · exfalso
        have h := (hcaps.2.2.2.1 hc).2.2.2.2.1
        have e : (span (ω.compose D) : ℤ) - ω.widthZ =
            ((span D : ℤ) - 1) * ω.period + ω.period := by rw [hspF]; ring
        rw [e, lastA _ (by omega) (by omega)] at h
        exact hnd (EA _ (by omega) (by omega) (by rw [h]; norm_num))
      · exact absurd (hcaps.2.2.2.2 hc).2.1 (noA s hs1 hsw)
    obtain ⟨hAt, -, -, hBs'⟩ := hcaps.2.1 hca
    have ht : t = 0 := by
      by_contra h
      exact noA t (by omega) (by omega) (hAt (by omega))
    have hwv : g ∣ ω.widthZ - v := by
      have e : ω.widthZ - v = ((span (ω.compose D) : ℤ) - v) - (span D : ℤ) * ω.period := by
        rw [hspF]; ring
      rw [e]; exact dvd_sub hFv (dvd_mul_of_dvd_right hgQ _)
    have hsv : g ∣ s - v := by
      rcases lt_or_eq_of_le hsw with hlt | heq
      · have h := hBs' hlt
        have e : (span (ω.compose D) : ℤ) - ω.widthZ + s =
            ((span D : ℤ) - 1) * ω.period + (ω.period + s) := by rw [hspF]; ring
        rw [e, lastB _ (by omega) (by omega)] at h
        have hd := EB (ω.period + s) (by omega) (by omega) (by rw [h]; norm_num)
        have e2 : s - v = (ω.period + s - v) - ω.period := by ring
        rw [e2]; exact dvd_sub (hgr.trans hd) hgQ
      · rw [heq]; exact hwv
    have hper := hcaps.1
    rw [hca, ht] at hper
    simp only [holesA, holesB] at hper
    have hres : ((((span (ω.compose D) - 1 : ℕ) : ℤ)) + 1) % ((ω.period.toNat : ℕ) : ℤ) ≠ 0 := by
      rw [hL, hqn]
      have e : (span (ω.compose D) : ℤ) - 1 + 1 = ω.widthZ + (span D : ℤ) * ω.period := by
        rw [hspF]; ring
      rw [e, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hwq]
      omega
    refine ⟨fun k h1 h2 h3 => ?_, fun k h1 h2 h3 => ?_, hFv⟩
    · refine dvd_of_periodExcept hper.2 (by omega) hgp (fun k _ _ hk => ?_) hfirstB htopB
        (fun _ => hres) k h1 (hLF k h2) h3
      have h0 := hmodQ k s (Finset.mem_singleton.mp hk)
      have : k - v = (k - s) + (s - v) := by ring
      rw [this]; exact dvd_add h0 hsv
    · have := dvd_of_periodExcept hper.1 (by omega) hgp
        (fun k _ _ hk => hmodQ k 0 (Finset.mem_singleton.mp hk)) hfirstA htopA (fun _ => hres) k
        h1 (hLF k h2) h3
      simpa using this

end Compose

/-! ### Row charts -/

/-- A connected diagram whose beta lists have the residues has the residues. -/
theorem wordResidue_of_cellProfile_eq {F : Diagram} (hF : IsConnectedSkew F) {n : ℕ}
    {P : Profile n} (hP : cellProfile F = ⟨n, P⟩) {g v : ℤ}
    (h : ∀ i, g ∣ P.xi i - v ∧ g ∣ P.zeta i) : WordResidue F g v := by
  classical
  obtain ⟨u, hu⟩ := hF.exists_translate_cells
  rw [hP] at hu
  have hPc : IsConnectedSkew P.cells := P.isConnectedSkew_cells
  have hsp : (span F : ℤ) = P.xi 0 := by
    rw [congrArg span hu, span_translate, Profile.span_cells]
  refine ⟨fun k h1 h2 h3 => ?_, fun k h1 h2 h3 => ?_, by rw [hsp]; exact (h 0).1⟩
  · rw [hsp] at h2
    have h2' : k < (span P.cells : ℤ) := by rw [Profile.span_cells]; exact h2
    rw [congrArg (fun D => wordB D k) hu, wordB_translate hPc u h1 h2',
      Endpoints.wordB_cells P h1 h2] at h3
    split_ifs at h3 with hk
    · obtain ⟨i, rfl⟩ := hk; exact (h i).1
    · exact absurd rfl h3
  · rw [hsp] at h2
    have h2' : k < (span P.cells : ℤ) := by rw [Profile.span_cells]; exact h2
    rw [congrArg (fun D => wordA D k) hu, wordA_translate hPc u h1 h2',
      Endpoints.wordA_cells P h1 h2] at h3
    split_ifs at h3 with hk
    · obtain ⟨i, rfl⟩ := hk; exact (h i).2
    · exact absurd rfl h3

theorem WordResidue.translate {F : Diagram} (hF : IsConnectedSkew F) {g v : ℤ}
    (h : WordResidue F g v) (u : ℤ × ℤ) : WordResidue (SkewGluing.translate u F) g v := by
  refine ⟨fun k h1 h2 h3 => ?_, fun k h1 h2 h3 => ?_, by rw [span_translate]; exact h.2.2⟩
  · rw [span_translate] at h2
    rw [wordB_translate hF u h1 h2] at h3
    exact h.1 k h1 h2 h3
  · rw [span_translate] at h2
    rw [wordA_translate hF u h1 h2] at h3
    exact h.2.1 k h1 h2 h3

/-- **A row-mark composite has the residues of its mark.** -/
theorem wordResidue_row_compose {μ : MarkedInner} {V : Diagram}
    (hμ : (⟨V, μ⟩ : Chart).IsProperLegal) (hrow : IsRowDiagram μ.E) :
    WordResidue (μ.compose V) μ.period μ.width := by
  obtain ⟨hV, -, hcard, hl⟩ := hμ
  change 2 ≤ μ.E.card at hcard
  change μ.IsLegal at hl
  have hEc : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨a, ha⟩ := hrow
  obtain ⟨lo, hi, hle, -, -, hE⟩ := exists_eq_translate_rowCells hEc.1 hEc.2.1 ha
  set m : ℕ := (hi - lo + 1).toNat with hm
  have hmZ : ((m : ℕ) : ℤ) = hi - lo + 1 := by rw [hm]; exact Int.toNat_of_nonneg (by omega)
  have hE' : μ.E = SkewGluing.translate (a, lo) (rowCells 0 (m : ℤ)) := by rw [hmZ]; exact hE
  have hm2 : 2 ≤ m := by
    have hc : (rowCells 0 (m : ℤ)).card = m := by
      unfold rowCells
      rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), Int.card_Ico]
      simp
    have : μ.E.card = m := by
      rw [hE', SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _), hc]
    omega
  obtain ⟨s, hs⟩ := MarkedInner.IsLegal.exists_isRowMark hl hE' hm2
  have hcp := hs.cellProfile_compose hV
  rw [hs.period, hs.width]
  refine wordResidue_of_cellProfile_eq hcp.1 hcp.2 fun i => ⟨?_, ?_⟩
  · rw [Profile.xi_lift]; simp
  · rw [Profile.zeta_lift]; exact dvd_mul_right _ _

/-- **A diagram with the residues of a row mark is a composite of that row mark.** -/
theorem exists_rowChart_of_wordResidue {F : Diagram} (hF : IsConnectedSkew F) (s : RowShift)
    (h : WordResidue F s.q s.w) (hrows : 0 < (cellProfile F).1) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ IsRowDiagram χ.ω.E := by
  obtain ⟨D, hD, v, hv⟩ :=
    exists_rowMark_compose_of_hasResidue s hF hrows (hasResidue_of_wordResidue hF s h)
  have hcard : 2 ≤ D.card := by
    have e1 : (cellProfile F).1 = (cellProfile D).1 := by
      rw [hv, cellProfile_translate (isConnectedSkew_rowMark_compose s hD),
        cellProfile_rowMark_compose s hD]
    have e2 := (cellProfile_spec hD).1
    have : numRows D ≤ D.card := Finset.card_image_le
    omega
  refine ⟨⟨D, rowMark s⟩, ⟨hD, hcard, ?_, rowMark_isLegal s⟩, ⟨v, hv⟩, ⟨0, fun x hx => ?_⟩⟩
  · change 2 ≤ (rowCells 0 (s.q + s.w)).card
    unfold rowCells
    rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), Int.card_Ico]
    have := s.two_le_q; omega
  · exact (mem_rowCells.mp hx).1

end SkewRibbonRecognition
