-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/LiteralMixed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/LiteralMixed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/LiteralMixed.lean (dependency closure of the cell admission)
import SkewGluing.FoldSupplied.HypMixed
import SkewRibbonRecognition.Children.ChartBridge
import SkewRibbonRecognition.Boundary.CycleFold
import SkewRibbonRecognition.Children.AlignedFinish

/-!
# A literal shift of a mixed composite folds its inner

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Zero-row comparisons and two-window
sewing" (`sec:boundary`, `ge:literal-mixed`).

Let `J = μ.E` carry a legal type-(d) mark of period `r`, width `v`, and let `P` be `J` itself or a
composition `A ∘_μ J` with `N_A ≥ 2`, up to translation.  If `0 < L < r`, `H ≥ r - 1`, `H + L ≤ N_P`
and `X_P(x + L) = X_P(x)`, `Y_P(x + L) ≤ Y_P(x)` for `0 ≤ x ≤ H`, then `J` has a proper legal
case-(d) chart of period `d = gcd(r, L)`, with `2 ≤ d < r`, `d ∤ v`, width `v mod d`, both factors
strictly smaller than `J` (`literal_mixed`).

The residue argument is `shift_class_eq` (an observed shift of an `r`-periodic native word makes it
`gcd(r, L)`-periodic) and `shift_class_antitone` (on the classes foreign to the projected column
ports, a nonincreasing comparison is an equality along its cycle).  The native words of `P` are
read through `native_row_J`, `native_col_J` for `P = J` and `native_row_compose`,
`native_col_compose` for a composition.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner

/-! ### The residue arithmetic -/

/-- The `r`-periodic extension to `ℤ` of a word on the residues modulo `r`. -/
def resWord (r : ℕ) (f : ℕ → ℤ) (z : ℤ) : ℤ := f (z % (r : ℤ)).toNat

theorem resWord_periodic {r : ℕ} (f : ℕ → ℤ) : Function.Periodic (resWord r f) r := by
  intro z; simp [resWord]

theorem resWord_nat {r : ℕ} (f : ℕ → ℤ) (x : ℕ) : resWord r f x = f (x % r) := by
  unfold resWord
  rw [← Int.natCast_mod, Int.toNat_natCast]

theorem toNat_emod_lt {r : ℕ} (hr : 0 < r) (z : ℤ) : (z % (r : ℤ)).toNat < r := by
  have := Int.emod_lt_of_pos z (by exact_mod_cast hr : (0 : ℤ) < r)
  have := Int.emod_nonneg z (by exact_mod_cast hr.ne' : (r : ℤ) ≠ 0)
  omega

/-- Reading the periodic extension at `z` and at `z + L` through the residue `x` of `z`. -/
theorem resWord_shift {r : ℕ} (hr : 0 < r) (f : ℕ → ℤ) (z : ℤ) (L : ℕ) :
    ∃ x : ℕ, x < r ∧ resWord r f z = f x ∧ resWord r f (z + L) = f ((x + L) % r) := by
  refine ⟨(z % (r : ℤ)).toNat, toNat_emod_lt hr z, rfl, ?_⟩
  have hzx : z % (r : ℤ) = ((z % (r : ℤ)).toNat : ℤ) := by
    have := Int.emod_nonneg z (by exact_mod_cast hr.ne' : (r : ℤ) ≠ 0); omega
  unfold resWord
  have : (z + L) % (r : ℤ) = (((z % (r : ℤ)).toNat + L : ℕ) : ℤ) % r := by
    push_cast
    rw [← hzx, Int.emod_add_emod]
  rw [this, ← Int.natCast_mod, Int.toNat_natCast]

theorem periodic_eq_of_mod {F : ℤ → ℤ} {g : ℕ} (hF : Function.Periodic F g) {x y : ℕ}
    (hxy : x % g = y % g) : F x = F y := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd.1 hxy)
  have hy : (y : ℤ) = x + k * g := by linarith
  rw [hy]
  exact (hF.int_mul k x).symm

/-- **An observed shift of a native word.**  If `U x = f (x mod r)` on `[0, M]` and
`U (x + L) = U x` for `0 ≤ x ≤ H`, with `r ≤ H + 1` and `H + L ≤ M`, then `f` is constant on the
residue classes modulo `gcd(r, L)`. -/
theorem shift_class_eq {r L H M : ℕ} (hr : 0 < r) (hH : r ≤ H + 1) (hHM : H + L ≤ M)
    {f U : ℕ → ℤ} (hU : ∀ x ≤ M, U x = f (x % r)) (hsh : ∀ x ≤ H, U (x + L) = U x) :
    Function.Periodic (resWord r f) (Nat.gcd r L) := by
  refine periodic_gcd (resWord_periodic f) ?_
  intro z
  obtain ⟨x, hxr, e2, e1⟩ := resWord_shift hr f z L
  have h1 := hsh x (by omega)
  rw [hU _ (by omega), hU _ (by omega), Nat.mod_eq_of_lt hxr] at h1
  rw [e1, e2, h1]

/-- **A nonincreasing shift on the foreign classes.**  Let `g = gcd(r, L)` and let `Fo` be a set of
residues modulo `g`.  If `U x = f (x mod r)` at every `x ≤ M` of a class in `Fo`, and
`U (x + L) ≤ U x` for every such `x ≤ H`, then `f` is constant on each class in `Fo`. -/
theorem shift_class_antitone {r L H M : ℕ} (hr : 0 < r) (hH : r ≤ H + 1) (hHM : H + L ≤ M)
    {f U : ℕ → ℤ} (Fo : ℕ → Prop) [DecidablePred Fo]
    (hU : ∀ x ≤ M, Fo (x % Nat.gcd r L) → U x = f (x % r))
    (hsh : ∀ x ≤ H, Fo (x % Nat.gcd r L) → U (x + L) ≤ U x) {x y : ℕ} (hx : x < r) (hy : y < r)
    (hxy : x % Nat.gcd r L = y % Nat.gcd r L) (hFo : Fo (x % Nat.gcd r L)) : f x = f y := by
  set g := Nat.gcd r L with hg
  have hgr : g ∣ r := Nat.gcd_dvd_left r L
  have hgL : g ∣ L := Nat.gcd_dvd_right r L
  let f' : ℕ → ℤ := fun k => if Fo (k % g) then f k else 0
  have hcls : ∀ k : ℕ, ((k + L) % r) % g = k % g := fun k => by
    rw [Nat.mod_mod_of_dvd _ hgr, Nat.add_mod, Nat.mod_eq_zero_of_dvd hgL, add_zero, Nat.mod_mod]
  have hcls' : ∀ k : ℕ, (k + L) % g = k % g := fun k => by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hgL, add_zero, Nat.mod_mod]
  have hper : Function.Periodic (resWord r f') L := by
    refine periodic_of_antitone_cycle hr (resWord_periodic f') fun z => ?_
    obtain ⟨x, hxr, e2, e1⟩ := resWord_shift hr f' z L
    rw [e1, e2]
    simp only [f', hcls]
    split_ifs with hF
    · have h1 := hsh x (by omega) hF
      have hF' : Fo ((x + L) % g) := by rw [hcls']; exact hF
      rw [hU _ (by omega) hF', hU _ (by omega) hF, Nat.mod_eq_of_lt hxr] at h1
      exact h1
    · exact le_rfl
  have hgper := periodic_gcd (resWord_periodic f') hper
  have := periodic_eq_of_mod hgper hxy
  rw [resWord_nat, resWord_nat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  have hFo' : Fo (y % g) := hxy ▸ hFo
  simpa only [f', hFo, hFo', ↓reduceIte] using this

/-! ### Native words of `J` and of a composition -/

section NativeWords

variable {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hcd : μ.case = .d) {s t : ℤ}
  (hph : μ.IsPhases s t)
include hl hcd hph

omit hcd hph in
theorem span_E_nat : span μ.E = μ.period.toNat + μ.width := by
  have h1 := hl.span_eq
  have h2 := period_toNat hl.1
  have : (span μ.E : ℤ) = ((μ.period.toNat + μ.width : ℕ) : ℤ) := by
    rw [h1]; push_cast; rw [h2]; rfl
  exact_mod_cast this

/-- The closed row word of `J` is its completed native row word `mnB B_J`. -/
theorem native_row_J : ∀ x ≤ span μ.E,
    closedX μ.E x = mnB (wordB μ.E) (x % μ.period.toNat) := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt
  have hN := span_E_nat hl
  set r := μ.period.toNat
  set v := μ.width
  intro x hx
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [closedX_zero, mnB]
  rcases Nat.lt_or_ge x r with hxr | hxr
  · rw [closedX_interior hx0 (by omega), Nat.mod_eq_of_lt hxr]
    simp [mnB, hx0.ne']
  obtain ⟨b, rfl⟩ : ∃ b, x = r + b := ⟨x - r, by omega⟩
  have hmod : (r + b) % r = b := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rw [closedX_interior (by omega) (by omega)]
    simp only [mnB, ↓reduceIte, add_zero]
    exact_mod_cast hw.B_r
  rcases Nat.lt_or_ge b v with hbv | hbv
  · rw [closedX_interior (by omega) (by omega)]
    simp only [mnB, hb0.ne', ↓reduceIte]
    push_cast
    exact hw.copyB b hb0 hbv
  · have hbv' : b = v := by omega
    subst hbv'
    rw [show r + v = span μ.E by omega, closedX_span (by omega)]
    simp only [mnB, hb0.ne', ↓reduceIte]
    exact hw.B_v.symm

/-- The closed column word of `J` is its completed native column word `mnA A_J` at every position
whose residue is neither contact. -/
theorem native_col_J : ∀ x ≤ span μ.E, x % μ.period.toNat ≠ t.toNat →
    x % μ.period.toNat ≠ s.toNat →
    closedY μ.E x = mnA (wordA μ.E) (x % μ.period.toNat) := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt; have hts := hw.t_lt; have hsv := hw.s_le
  have hN := span_E_nat hl
  set r := μ.period.toNat
  set v := μ.width
  intro x hx hxt hxs
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [closedY_zero, mnA]
  rcases Nat.lt_or_ge x r with hxr | hxr
  · rw [closedY_interior hx0 (by omega), Nat.mod_eq_of_lt hxr]
    simp [mnA, hx0.ne']
  obtain ⟨b, rfl⟩ : ∃ b, x = r + b := ⟨x - r, by omega⟩
  have hmod : (r + b) % r = b := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod] at hxt hxs ⊢
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rw [closedY_interior (by omega) (by omega)]
    simp only [mnA, ↓reduceIte, add_zero]
    have := hw.A_r
    simp only [show 1 ≤ t.toNat ↔ True from iff_true_intro (by omega), ↓reduceIte] at this
    exact_mod_cast this
  rcases Nat.lt_or_ge b v with hbv | hbv
  · rw [closedY_interior (by omega) (by omega)]
    simp only [mnA, hb0.ne', ↓reduceIte]
    push_cast
    rw [hw.copyA b hb0 hbv]
    simp only [hxs, hxt, ↓reduceIte]; ring
  · have hbv' : b = v := by omega
    subst hbv'
    rw [show r + v = span μ.E by omega, closedY_span (by omega)]
    simp only [mnA, hb0.ne', ↓reduceIte]
    rw [hw.A_v]
    simp only [show ¬ s.toNat = v from fun h => hxs h.symm, ↓reduceIte]

end NativeWords

/-! ### Native words of a composition -/

/-- An interior word periodic off `S` reduces to its first period. -/
theorem periodExcept_reduce {N r : ℕ} {S : Finset ℤ} {W : ℤ → ℤ}
    (hper : PeriodWords.PeriodExcept (N - 1) r S W) (hr : 0 < r) (hrN : r < N) :
    ∀ x : ℕ, 1 ≤ x → x < N → ((x % r : ℕ) : ℤ) ∉ S →
      W x = W ((if x % r = 0 then r else x % r : ℕ) : ℤ) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro h1 h2 hS
    rcases lt_trichotomy x r with hlt | heq | hgt
    · rw [Nat.mod_eq_of_lt hlt]
      simp only [show x ≠ 0 by omega, ↓reduceIte]
    · subst heq; simp
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + r := ⟨x - r, by omega⟩
      have hmod : (y + r) % r = y % r := Nat.add_mod_right y r
      rw [hmod] at hS ⊢
      have hy1 : 1 ≤ y := by
        by_contra h0
        have : y = 0 := by omega
        subst this
        exact absurd (show ((0 + r) : ℕ) = r by simp) (by omega)
      have hmem : (y : ℤ) ∈ Finset.Icc (1 : ℤ) (((N - 1 : ℕ) : ℤ) - (r : ℤ)) := by
        rw [Finset.mem_Icc]; constructor <;> omega
      have hS' : (y : ℤ) % (r : ℤ) ∉ S := by exact_mod_cast hS
      have := hper (y : ℤ) hmem hS'
      rw [show ((y + r : ℕ) : ℤ) = (y : ℤ) + r by push_cast; ring, ← this]
      exact ih y (by omega) hy1 (by omega) hS

section Compose

variable {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hcd : μ.case = .d) {s t : ℤ}
  (hph : μ.IsPhases s t) {A : Diagram} (hA : IsConnectedSkew A) (hA2 : 2 ≤ span A)
include hl hcd hph hA hA2

theorem native_row_compose : ∀ x ≤ span (μ.compose A),
    closedX (μ.compose A) x = mnB (wordB μ.E) (x % μ.period.toNat) := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt
  obtain ⟨hN, -, -⟩ := mixed_bridge_d hl hA hcd hA2
  have hper := (hl.periodExcept_d hA hcd hph).2
  have caps := hl.caps_d hA hcd hph
  have hG := period_toNat hl.1
  set r := μ.period.toNat
  set v := μ.width
  set P := μ.compose A
  have hbig : 2 * r ≤ span A * r := Nat.mul_le_mul_right r hA2
  have hrN : r < span P := by omega
  intro x hx
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [closedX_zero, mnB]
  rcases Nat.lt_or_ge x (span P) with hxN | hxN
  · rw [closedX_interior hx0 hxN,
      periodExcept_reduce hper (by omega) hrN x hx0 hxN (by simp [holesB, hcd])]
    split_ifs with h0
    · rw [h0]; simp only [mnB, ↓reduceIte]
      rw [show ((r : ℕ) : ℤ) = μ.period from hG]; exact caps.2.2.2.2.2
    · simp only [mnB, h0, ↓reduceIte]
      exact (wordB_E_eq_compose hl hA (Nat.one_le_iff_ne_zero.mpr h0)
        (Nat.mod_lt _ (by omega))).symm
  · have hxe : x = span P := by omega
    have hmod : x % r = v := by
      rw [hxe, hN, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hvr]
    rw [hxe, closedX_span (by omega), ← hxe, hmod]
    simp only [mnB, show v ≠ 0 by omega, ↓reduceIte]
    exact hw.B_v.symm

theorem native_col_compose : ∀ x ≤ span (μ.compose A), x % μ.period.toNat ≠ t.toNat →
    x % μ.period.toNat ≠ s.toNat →
    closedY (μ.compose A) x = mnA (wordA μ.E) (x % μ.period.toNat) := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt; have hts := hw.t_lt; have hsv := hw.s_le
  obtain ⟨hN, -, -⟩ := mixed_bridge_d hl hA hcd hA2
  have hper := (hl.periodExcept_d hA hcd hph).1
  have hG := period_toNat hl.1
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  set r := μ.period.toNat
  set v := μ.width
  set P := μ.compose A
  have hbig : 2 * r ≤ span A * r := Nat.mul_le_mul_right r hA2
  have hrN : r < span P := by omega
  intro x hx hxt hxs
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [closedY_zero, mnA]
  rcases Nat.lt_or_ge x (span P) with hxN | hxN
  · have hS : ((x % r : ℕ) : ℤ) ∉ holesA μ.case s t := by
      simp only [holesA, hcd, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> omega
    rw [closedY_interior hx0 hxN, periodExcept_reduce hper (by omega) hrN x hx0 hxN hS]
    split_ifs with h0
    · rw [h0]; simp only [mnA, ↓reduceIte]
      rw [show ((r : ℕ) : ℤ) = μ.period from hG]
      exact hl.wordA_period_d hA hA2 hcd hph (by omega)
    · simp only [mnA, h0, ↓reduceIte]
      exact (wordA_E_eq_compose hl hA (Nat.one_le_iff_ne_zero.mpr h0)
        (Nat.mod_lt _ (by omega))).symm
  · have hxe : x = span P := by omega
    have hmod : x % r = v := by
      rw [hxe, hN, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hvr]
    rw [hmod] at hxs
    rw [hxe, closedY_span (by omega), ← hxe, hmod]
    simp only [mnA, show v ≠ 0 by omega, ↓reduceIte]
    rw [hw.A_v]
    simp only [show ¬ s.toNat = v from fun h => hxs h.symm, ↓reduceIte]

end Compose

/-! ### `ge:literal-mixed` -/

/-- An indicator word constant on one residue class modulo `d` makes the class full or empty. -/
theorem fullOrEmpty_of_const {S : Finset ℕ} {f : ℕ → ℤ} {d r ρ : ℕ} (hr : 0 < r) (hdr : d ∣ r)
    (hρ : ρ < d) (hf : ∀ k < r, k % d = ρ → f k = if k ∈ S then 1 else 0)
    (hc : ∀ x y, x < r → y < r → x % d = y % d → x % d = ρ → f x = f y) :
    (∀ j, j < r / d → j * d + ρ ∈ S) ∨ (∀ j, j < r / d → j * d + ρ ∉ S) := by
  have hdr' : d ≤ r := Nat.le_of_dvd hr hdr
  have hpos : ∀ j, j < r / d → j * d + ρ < r := by
    intro j hj
    have h1 : (j + 1) * d ≤ r / d * d := Nat.mul_le_mul_right d hj
    rw [Nat.div_mul_cancel hdr] at h1
    nlinarith
  have hmod : ∀ j, (j * d + ρ) % d = ρ := fun j => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hρ]
  have hρr : ρ < r := by omega
  have hρρ : ρ % d = ρ := Nat.mod_eq_of_lt hρ
  by_cases hS : ρ ∈ S
  · left
    intro j hj
    have e := hc (j * d + ρ) ρ (hpos j hj) hρr (by rw [hmod, hρρ]) (hmod j)
    rw [hf _ (hpos j hj) (hmod j), hf ρ hρr hρρ] at e
    by_contra hn
    simp only [hS, hn, ↓reduceIte] at e
    exact absurd e (by norm_num)
  · right
    intro j hj hn
    have e := hc (j * d + ρ) ρ (hpos j hj) hρr (by rw [hmod, hρρ]) (hmod j)
    rw [hf _ (hpos j hj) (hmod j), hf ρ hρr hρρ] at e
    simp only [hS, hn, ↓reduceIte] at e
    exact absurd e (by norm_num)

/-- **`ge:literal-mixed`.**  Let `μ` be a legal type-(d) mark on `J = μ.E`, of period `r` and width
`v`, and let `P` be a translate of `J` (a one-cell outer) or of `A ∘_μ J` with `N_A ≥ 2`.  If
`0 < L < r`, `r ≤ H + 1`, `H + L ≤ N_P`, `X_P(x + L) = X_P(x)` and `Y_P(x + L) ≤ Y_P(x)` for
`0 ≤ x ≤ H`, then `J` has a proper legal case-(d) chart of period `d = gcd(r, L)`, with
`2 ≤ d < r`, `d ∤ v`, width `v mod d`, both factors strictly smaller than `J`. -/
theorem literal_mixed {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hcd : μ.case = .d)
    {P : Diagram}
    (hP : (∃ u, P = translate u μ.E) ∨
      ∃ A : Diagram, IsConnectedSkew A ∧ 2 ≤ span A ∧ ∃ u, P = translate u (μ.compose A))
    {L H : ℕ} (hL0 : 0 < L) (hLr : L < μ.period.toNat) (hH : μ.period.toNat ≤ H + 1)
    (hHN : H + L ≤ span P) (hX : ∀ x ≤ H, closedX P (x + L) = closedX P x)
    (hY : ∀ x ≤ H, closedY P (x + L) ≤ closedY P x) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧
      χ.period = (Nat.gcd μ.period.toNat L : ℤ) ∧ χ.ω.case = .d ∧
      χ.ω.width = μ.width % Nat.gcd μ.period.toNat L ∧
      2 ≤ Nat.gcd μ.period.toNat L ∧ Nat.gcd μ.period.toNat L < μ.period.toNat ∧
      0 < μ.width % Nat.gcd μ.period.toNat L ∧
      χ.ω.E.card < μ.E.card ∧ χ.D.card < μ.E.card := by
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt
  set r := μ.period.toNat with hrdef
  set v := μ.width with hvdef
  set d := Nat.gcd r L with hddef
  have hr : 0 < r := by omega
  have hdr : d ∣ r := Nat.gcd_dvd_left r L
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left L hr
  have hdL : d ≤ L := Nat.le_of_dvd hL0 (Nat.gcd_dvd_right r L)
  -- the native words of `P`
  have hwords : (∀ x ≤ span P, closedX P x = mnB (wordB μ.E) (x % r)) ∧
      (∀ x ≤ span P, x % r ≠ t.toNat → x % r ≠ s.toNat →
        closedY P x = mnA (wordA μ.E) (x % r)) := by
    rcases hP with ⟨u, rfl⟩ | ⟨A, hA, hA2, u, rfl⟩
    · have hJ := hl.isConnectedSkew_E
      rw [span_translate]
      exact ⟨fun x hx => by rw [closedX_translate hJ u hx]; exact native_row_J hl hcd hph x hx,
        fun x hx h1 h2 => by
          rw [closedY_translate hJ u hx]; exact native_col_J hl hcd hph x hx h1 h2⟩
    · have hC := hl.1.isConnectedSkew_compose hA
      rw [span_translate]
      exact ⟨fun x hx => by
          rw [closedX_translate hC u hx]; exact native_row_compose hl hcd hph hA hA2 x hx,
        fun x hx h1 h2 => by
          rw [closedY_translate hC u hx]; exact native_col_compose hl hcd hph hA hA2 x hx h1 h2⟩
  obtain ⟨hrow, hcol⟩ := hwords
  -- the row classes
  have hper := shift_class_eq hr hH hHN hrow hX
  have hrowc : ∀ x y, x < r → y < r → x % d = y % d →
      mnB (wordB μ.E) x = mnB (wordB μ.E) y := by
    intro x y hx hy hxy
    have := periodic_eq_of_mod hper hxy
    rwa [resWord_nat, resWord_nat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  have hB0 : mnB (wordB μ.E) 0 = 0 := by simp [mnB]
  have hBv : mnB (wordB μ.E) v = 1 := by
    simp only [mnB, show v ≠ 0 by omega, ↓reduceIte]; exact hw.B_v
  have hvd : 0 < v % d := by
    by_contra h0
    have := hrowc v 0 hvr hr (by rw [Nat.zero_mod]; omega)
    rw [hB0, hBv] at this
    exact absurd this (by norm_num)
  have hd2 : 2 ≤ d := by
    by_contra h
    have : d = 1 := by omega
    rw [this, Nat.mod_one] at hvd
    omega
  -- the foreign column classes
  have hmodd : ∀ x : ℕ, (x % r) % d = x % d := fun x => Nat.mod_mod_of_dvd x hdr
  have hcolc : ∀ x y, x < r → y < r → x % d = y % d → x % d ≠ t.toNat % d →
      x % d ≠ s.toNat % d → mnA (wordA μ.E) x = mnA (wordA μ.E) y := by
    intro x y hx hy hxy hxt hxs
    refine shift_class_antitone hr hH hHN (U := closedY P)
      (fun ρ => ρ ≠ t.toNat % d ∧ ρ ≠ s.toNat % d) (fun z hz hF => ?_)
      (fun z hz _ => hY z hz) hx hy hxy ⟨hxt, hxs⟩
    refine hcol z hz (fun e => hF.1 ?_) (fun e => hF.2 ?_)
    · rw [← hmodd, e]
    · rw [← hmodd, e]
  have hBall : FullOrEmptyAll (mixRowSet μ.E r) d r := by
    intro ρ hρ
    exact fullOrEmpty_of_const hr hdr hρ (fun k hk _ => hw.mnB_eq_mem hk)
      (fun x y hx hy hxy _ => hrowc x y hx hy hxy)
  have hCoff : FullOrEmptyOff2 (mixColSet μ.E r t.toNat) d r t.toNat s.toNat := by
    intro ρ hρ hρt hρs
    refine fullOrEmpty_of_const hr hdr hρ (fun k hk hkρ => hw.mnA_eq_mem hk ?_)
      (fun x y hx hy hxy hxρ => hcolc x y hx hy hxy (hxρ ▸ hρt) (hxρ ▸ hρs))
    intro e; apply hρt; rw [← hkρ, e]
  obtain ⟨χ, hχ, hχF, hχp, hχc, hχw, -, -, hE, hD⟩ :=
    mixed_fold hl.1 hl.2 hcd hph hd2 hdr (by omega) hBall hCoff
  exact ⟨χ, hχ, hχF, hχp, hχc, hχw, hd2, by omega, hvd, hE, hD⟩

/-! ### Normalizing a chart of a translate -/

/-- A chart of `F` can be translated so that its parent is literally `F`. -/
theorem Chart.exists_parent_eq {χ : Chart} (hχ : χ.IsProperLegal) {F : Diagram}
    (hF : χ.IsChartOf F) :
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.parent = F ∧ χ'.D = χ.D ∧ χ'.period = χ.period ∧
      χ'.ω.case = χ.ω.case ∧ χ'.ω.width = χ.ω.width ∧ χ'.ω.E.card = χ.ω.E.card := by
  obtain ⟨u, rfl⟩ := hF
  refine ⟨⟨χ.D, χ.ω.translate u⟩, ⟨hχ.1, hχ.2.1, ?_, isLegal_translate u hχ.2.2.2⟩,
    (compose_translate u χ.D χ.ω), rfl, period_translate u χ.ω, rfl, width_translate u χ.ω, ?_⟩
  · show 2 ≤ (SkewGluing.translate u χ.ω.E).card
    rw [card_translate]; exact hχ.2.2.1
  · show (SkewGluing.translate u χ.ω.E).card = χ.ω.E.card
    exact card_translate u _

/-- **`ge:literal-mixed`, the aligned finish.**  Under the hypotheses of `literal_mixed`, the fold
of `J` aligns through the original period `r`: for every connected source outer `V` with at least
two cells, `V ∘_μ J` has a proper chart through the folded marked inner of period `d`, with a
strictly smaller outer, and the displayed chart of `V ∘_μ J` is not source-minimal. -/
theorem literal_mixed_aligned {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hcd : μ.case = .d)
    {P : Diagram}
    (hP : (∃ u, P = translate u μ.E) ∨
      ∃ A : Diagram, IsConnectedSkew A ∧ 2 ≤ span A ∧ ∃ u, P = translate u (μ.compose A))
    {L H : ℕ} (hL0 : 0 < L) (hLr : L < μ.period.toNat) (hH : μ.period.toNat ≤ H + 1)
    (hHN : H + L ≤ span P) (hX : ∀ x ≤ H, closedX P (x + L) = closedX P x)
    (hY : ∀ x ≤ H, closedY P (x + L) ≤ closedY P x) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.parent = μ.E ∧
      χ.period = (Nat.gcd μ.period.toNat L : ℤ) ∧ χ.ω.case = .d ∧
      χ.ω.width = μ.width % Nat.gcd μ.period.toNat L ∧
      ∀ V : Diagram, IsConnectedSkew V → 2 ≤ V.card →
        (∃ B : Diagram, (Chart.mk B χ.ω).IsProperLegal ∧
          (Chart.mk B χ.ω).IsChartOf (μ.compose V) ∧ B.card < (μ.compose V).card) ∧
        ¬ (Chart.mk V μ).IsSourceMinimal (μ.compose V) := by
  obtain ⟨χ₀, hχ₀, hF, hp, hc, hw, hd2, hdr, -, -, -⟩ :=
    literal_mixed hl hcd hP hL0 hLr hH hHN hX hY
  obtain ⟨χ, hχ, hpar, -, hp', hc', hw', -⟩ := Chart.exists_parent_eq hχ₀ hF
  have hG := period_toNat hl.1
  have hdvd : χ.period ∣ μ.period := by
    rw [hp', hp, ← hG]
    exact Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
  have hlt : χ.period < μ.period := by
    rw [hp', hp, ← hG]; exact_mod_cast hdr
  refine ⟨χ, hχ, hpar, hp'.trans hp, hc'.trans hc, hw'.trans hw, fun V hV hV2 => ⟨?_, ?_⟩⟩
  · obtain ⟨B, h1, h2, h3, -⟩ := aligned_finish_chart hχ hl.1 hpar.symm hdvd hV hV2
    exact ⟨B, h1, h2, h3⟩
  · exact aligned_finish_not_minimal hχ hl.1 hpar.symm hdvd hlt hV

end SkewRibbonRecognition
