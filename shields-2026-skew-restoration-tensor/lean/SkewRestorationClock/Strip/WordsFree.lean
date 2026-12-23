/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsFree.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsWire
import SkewRestorationClock.Compensation.Comp2FreeFinal
import SkewRestorationClock.Compensation.Comp2SumProfiles

/-!
# `lem:free-action` with the cap hypotheses replaced by the strip facts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`) and «Calibration on the pitch grid» (`eq:two-frames`).

`free_action_final_strip` is `free_action_final` with the turned choices and the four initial caps
supplied by the strip results: `A := B^*` (the adjoint of the neutral head through the child), the
initial heads `I', J, I, J'` are the heads at the block `0` of the left source, of the child, of
the turned child and of the turned source (`neutralHead`, `neutralHeadTurn` at `0`), `cA'`, `cB`,
`cB'` come from `initialCap_strip`, `cA` from the turned half of `capIdentification_strip_pair`, and
`hBA'` from `neutralHead_rotate_adj`.

`free_action_final_strip_profiles` replaces `hsum` by the equality of the spans and of the Schur
functions of the two boards (`hsum_of_profiles'`, `hsum_strip`).

Remaining inputs, in the statement: the Gram matrix `W` agrees through degree `w` with `H Γ` of the
left strip (`hWL`) and of the child strip (`hWK`), the turned data are the half-turn of the left
data (`hERω`, `hERR`), the common initial sums `hsum`, and every hypothesis of
`free_action_final` that is not a cap or a turn (`hloc`, `hnb`, `hdir`, `hfree`, the board `LH`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Grid PowerSeries Matrix

theorem castMat_self {n : ℕ} (h : n = n) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField) :
    castMat h M = M := by
  ext i j
  simp [castMat]

theorem castMat_castMat {n n' n'' : ℕ} (h : n = n') (h' : n' = n'')
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField) :
    castMat h' (castMat h M) = castMat (h.trans h') M := by
  subst h; subst h'
  simp only [castMat_self]

theorem initialCap_castMat {n n' : ℕ} (h : n = n')
    {I N : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField} (hc : InitialCap I N) :
    InitialCap (castMat h I) (castMat h N) := by
  subst h
  simp only [castMat_self]
  exact hc

theorem castMat_adj_gram {n n' : ℕ} (h : n = n') {G W : LambdaField⟦X⟧}
    (hGW : ∀ m ≤ n', coeff m W = coeff m G) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField) :
    castMat h (adj (Operators.gram n G) X) = adj (Operators.gram n' W) (castMat h X) := by
  subst h
  simp only [castMat_self]
  rw [gram_congr (fun m hm => (hGW m hm).symm)]

variable {p a : ℕ} {fpr : Lambda}

/-- The inner mark of a child. -/
def childω : EndData p a ⊕ TermData fpr p a → MarkedInner
  | .inl E => E.ω
  | .inr T => T.ω

/-- The outer of a child. -/
def childA : EndData p a ⊕ TermData fpr p a → Diagram
  | .inl E => E.A
  | .inr T => T.A

/-- The row outer of a child. -/
def childR : EndData p a ⊕ TermData fpr p a → Diagram
  | .inl E => E.R
  | .inr T => T.R

theorem childOf_n (hf : Prime fpr) (E : EndData p a ⊕ TermData fpr p a) :
    (childOf hf E).n = (childω E).width := by
  cases E <;> rfl

theorem childOf_Bm (hf : Prime fpr) (E : EndData p a ⊕ TermData fpr p a) :
    castMat (childOf_n hf E) (childOf hf E).Bm = neutralHead (childω E) (childR E) p a := by
  cases E <;> exact castMat_self _ _

/-- The strip hypotheses of a child. -/
theorem childStrip (E : EndData p a ⊕ TermData fpr p a) :
    ∃ s t N : ℕ, (childω E).IsLegal ∧ (childω E).period = p ∧ 2 ≤ p ∧
      (childω E).HasPhases s t ∧ IsConnectedSkew (childA E) ∧ IsConnectedSkew (childR E) ∧
      span (childR E) = N ∧ (∀ i, 1 ≤ i → i ≤ N → wordY (childR E) i = 0) ∧ 1 ≤ a ∧ a < N := by
  cases E with
  | inl E =>
    exact ⟨E.s, E.t, E.N, E.hω, E.hp, E.hf2, E.hph, E.hA, E.hR, E.hspR, E.hRrow, E.ha,
      by have := E.haM; have := E.hMN; omega⟩
  | inr T =>
    have hp0 : 0 < p := by have := T.hf2; omega
    have h1 : a * p ≤ T.M * p := by have := T.hhead; omega
    have h2 : a ≤ T.M := Nat.le_of_mul_le_mul_right h1 hp0
    exact ⟨T.s, T.t, T.N, T.hω, T.hp, T.hf2, T.hph, T.hA, T.hR, T.hspR, T.hRrow, T.ha,
      by have := T.hMN; omega⟩

/-- **`lem:free-action` with the caps and the turned choices from the strip facts.**  See the
module docstring for the remaining inputs. -/
theorem free_action_final_strip {S : ℕ+} {c r : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {m : ℕ} (EL ER : EndData p a) (EY : EndData p a ⊕ TermData fpr p a)
    (hK : (childOf hf EY).n = EL.ω.width) (hR : ER.ω.width = EL.ω.width)
    (hERω : ER.ω = EL.ω.rotate) (hERR : ER.R = rotate EL.R)
    (hw : a * p + (EL.ω.width + 1) ≤ m + 1) {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (hWL : ∀ n ≤ EL.ω.width, coeff n W = coeff n (jtSeries * gammaPair (EL.ω.compose EL.R)))
    (hWK : ∀ n ≤ EL.ω.width,
      coeff n W = coeff n (jtSeries * gammaPair ((childω EY).compose (childR EY))))
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a * p + (EL.ω.width + 1)))
    (h0Y : constantCoeff (childOf hf EY).U = 1) (h0L : constantCoeff EL.signal = 1)
    (h0R : constantCoeff ER.signal = 1)
    (hloc : LocSeries fpr (a * p + EL.ω.width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) (childOf hf EY).U ∧
      LocSeries fpr (a * p + EL.ω.width) EL.signal ∧
      LocSeries fpr (a * p + EL.ω.width) ER.signal)
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU m LH jtSeries * (childOf hf EY).U - EL.signal * ER.signal))
    (hsum : castMat ((childOf_n hf EY).symm.trans hK)
        (neutralHeadTurn (childω EY) (childA EY) p 0) +
      castMat ((childOf_n hf EY).symm.trans hK) (neutralHead (childω EY) (childA EY) p 0) =
      neutralHead EL.ω EL.A p 0 + castMat hR (neutralHead ER.ω ER.A p 0))
    (hdir : ∀ x : Fin (EL.ω.width + 1) → Lambda, rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        Direction fpr m (a * p) (lamVec x) D f ∧ EL.Dir D f ∧
          (childOf hf EY).Dir D f ∧ ER.Dir D f)
    (hfree : ∀ x : Fin (EL.ω.width + 1) → Lambda, rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∀ j : Fin (EL.ω.width + 1),
      LetterFree S ((neutralHead EL.ω EL.R p a *ᵥ lamVec x) j +
        (castMat hR (neutralHead ER.ω ER.R p a) *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1) *ᵥ lamVec x) j -
        (castMat hK (childOf hf EY).Bm *ᵥ lamVec x) j)) :
    AgreesOnR0 W (adj (Operators.gram EL.ω.width W) (castMat hK (childOf hf EY).Bm))
      (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1)) := by
  have hGu := isUnit_det_gram (w := EL.ω.width) hW
  have hGs := gram_symm (w := EL.ω.width) W
  have hK' : (childω EY).width = EL.ω.width := (childOf_n hf EY).symm.trans hK
  obtain ⟨sK, tK, NK, hωK, hpK, hf2K, hphK, hAK, hRK, hspK, hRrowK, ha1K, haNK⟩ := childStrip EY
  have hBm : castMat hK (childOf hf EY).Bm =
      castMat hK' (neutralHead (childω EY) (childR EY) p a) := by
    rw [← childOf_Bm hf EY, castMat_castMat]
  -- the left source end
  have haNL : a < EL.N := by have := EL.haM; have := EL.hMN; omega
  have cA' := initialCap_strip EL.hω EL.hp EL.hf2 EL.hph EL.hA EL.hR EL.hspR EL.hRrow EL.ha haNL
  -- the turned source end
  have haNR : a < ER.N := by have := ER.haM; have := ER.hMN; omega
  have cB' := initialCap_castMat hR
    (initialCap_strip ER.hω ER.hp ER.hf2 ER.hph ER.hA ER.hR ER.hspR ER.hRrow ER.ha haNR)
  -- the child strip, both readings
  obtain ⟨cTurn, cInit⟩ := capIdentification_strip_pair hωK hpK hf2K hphK hAK hRK hspK hRrowK
    ha1K (a := a) (k := NK - a) (by omega) (by omega)
  have cB := initialCap_castMat hK' cInit.1
  have eA : adj (Operators.gram EL.ω.width W) (castMat hK (childOf hf EY).Bm) =
      castMat hK' (neutralHeadTurn (childω EY) (childR EY) p (NK - a)) := by
    rw [hBm, ← castMat_adj_gram hK' hWK, ← neutralHeadTurn_eq_adj hωK hpK hf2K hRK hspK hRrowK
      (a := a) (k := NK - a) (by omega) ha1K (by omega)]
  have cA : InitialCap (castMat hK' (neutralHeadTurn (childω EY) (childA EY) p 0))
      (adj (Operators.gram EL.ω.width W) (castMat hK (childOf hf EY).Bm)) := by
    rw [eA]; exact initialCap_castMat hK' cTurn
  -- the turned choice through the source
  have hBA' : castMat hR (neutralHead ER.ω ER.R p a) =
      adj (Operators.gram EL.ω.width W) (neutralHead EL.ω EL.R p a) := by
    have key : ∀ (ω₂ : MarkedInner) (R₂ : Diagram) (h1 : ω₂ = EL.ω.rotate) (h2 : R₂ = rotate EL.R)
        (h : ω₂.width = EL.ω.width), castMat h (neutralHead ω₂ R₂ p a) =
        adj (Operators.gram EL.ω.width (jtSeries * gammaPair (EL.ω.compose EL.R)))
          (neutralHead EL.ω EL.R p a) := by
      intro ω₂ R₂ h1 h2 h
      subst h1; subst h2
      exact neutralHead_rotate_adj EL.hω EL.hp EL.hf2 EL.hph' EL.hR EL.hspR EL.hRrow
        (a := a) (k := EL.N - a) (by omega) EL.ha (by omega)
    rw [key ER.ω ER.R hERω hERR hR, gram_congr (fun n hn => (hWL n hn).symm)]
  have hBA : castMat hK (childOf hf EY).Bm =
      adj (Operators.gram EL.ω.width W)
        (adj (Operators.gram EL.ω.width W) (castMat hK (childOf hf EY).Bm)) :=
    (adj_adj hGu hGs _).symm
  have cB2 : InitialCap (castMat hK' (neutralHead (childω EY) (childA EY) p 0))
      (castMat hK (childOf hf EY).Bm) := by
    rw [hBm]; exact cB
  exact free_action_final hf hfe hc hcS hr EL ER EY hK hR hw hW hLH h0H lH cH h0Y h0L h0R hloc hnb
    _ _ _ _ _ hBA hBA' hsum cA cB2 cA' cB' hdir hfree

theorem antiT_cast {m m' : ℕ} (h : m = m')
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : antiT (h ▸ L) =
      (h ▸ antiT L : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField) := by
  subst h; rfl

/-- **The initial sums of two profiles with the boards at their own spans** (`hsum_of_profiles'`
with the transports removed). -/
theorem hsum_profiles_own {n n' : ℕ} (PF : Profile n) (PH : Profile n')
    (hm : Prof.span PH = Prof.span PF) (hS : PF.schur = PH.schur) (hw0 : 0 < Prof.span PF)
    (a w : ℕ) :
    Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) a a (w + 1) +
        Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
          a a (w + 1) =
      Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) a a (w + 1) +
        Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          a a (w + 1) := by
  have h := hsum_of_profiles' PF PH hm hS hw0 a (w + 1)
  rw [antiT_cast hm, blk_projOp_cast hm, blk_projOp_cast hm] at h
  exact h

/-- **The common initial sums of the strip boards** from `hsum_of_profiles'`: if the composites
`ωK ∘ AK` (the child) and `ωE ∘ AE` (the source) have boards of the same span and the same Schur
function, the initial heads of the child and of its turn sum to those of the source and of its turn
(the turned source through the half-turned data `(ω₂, A₂) = (ωE*, AE*)`). -/
theorem hsum_strip {p : ℕ} {ωK ωE ω₂ : MarkedInner} {AK AE A₂ : Diagram} (hf : 2 ≤ p)
    (hωK : ωK.IsLegal) (hpK : ωK.period = p) (hωE : ωE.IsLegal) (hAK : IsConnectedSkew AK)
    (hAE : IsConnectedSkew AE) (hwK : ωK.width = ωE.width)
    (hm : Prof.span (cellProfile (ωE.compose AE)).2 = Prof.span (cellProfile (ωK.compose AK)).2)
    (hS : (cellProfile (ωK.compose AK)).2.schur = (cellProfile (ωE.compose AE)).2.schur)
    (h1 : ω₂ = ωE.rotate) (h2 : A₂ = rotate AE) (hR : ω₂.width = ωE.width) :
    castMat hwK (neutralHeadTurn ωK AK p 0) + castMat hwK (neutralHead ωK AK p 0) =
      neutralHead ωE AE p 0 + castMat hR (neutralHead ω₂ A₂ p 0) := by
  subst h1; subst h2
  have hw := width_lt_of_legal hωK hpK
  have hpos := Words.span_pos hAK
  have hw0 : 0 < Prof.span (cellProfile (ωK.compose AK)).2 := by
    rw [strip_span hωK hpK hAK]; nlinarith
  have h := hsum_profiles_own (cellProfile (ωK.compose AK)).2 (cellProfile (ωE.compose AE)).2 hm
    hS hw0 0 ωE.width
  have e1 : castMat hwK (neutralHeadTurn ωK AK p 0) =
      Operators.blk (projOp (Prof.span (cellProfile (ωK.compose AK)).2)
        (antiT (bdL (ωK.compose AK))) jtSeries) 0 0 (ωE.width + 1) := by
    unfold neutralHeadTurn; simp only [Nat.zero_mul]; exact castMat_blk hwK _ 0
  have e2 : castMat hwK (neutralHead ωK AK p 0) =
      Operators.blk (projOp (Prof.span (cellProfile (ωK.compose AK)).2)
        (bdL (ωK.compose AK)) jtSeries) 0 0 (ωE.width + 1) := by
    unfold neutralHead; simp only [Nat.zero_mul]; exact castMat_blk hwK _ 0
  have e3 : neutralHead ωE AE p 0 =
      Operators.blk (projOp (Prof.span (cellProfile (ωE.compose AE)).2)
        (bdL (ωE.compose AE)) jtSeries) 0 0 (ωE.width + 1) := by
    unfold neutralHead; simp only [Nat.zero_mul]
  have e4 : castMat hR (neutralHead ωE.rotate (rotate AE) p 0) =
      Operators.blk (projOp (Prof.span (cellProfile (ωE.compose AE)).2)
        (antiT (bdL (ωE.compose AE))) jtSeries) 0 0 (ωE.width + 1) := by
    have := neutralHead_rotate_castMat (p := p) hωE hAE 0
    rw [show hR = MarkedInner.width_rotate ωE from rfl, this]
    unfold neutralHeadTurn; simp only [Nat.zero_mul]
  rw [e1, e2, e3, e4]
  exact (add_comm _ _).trans h

/-- **`lem:free-action` with the caps, the turned choices and the common initial sums from the strip
facts.**  `hsum` is replaced by the equality of the spans and of the Schur functions of the
boards of the child and of the left source (`hsum_of_profiles'`). -/
theorem free_action_final_strip_profiles {S : ℕ+} {c r : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {m : ℕ} (EL ER : EndData p a) (EY : EndData p a ⊕ TermData fpr p a)
    (hK : (childOf hf EY).n = EL.ω.width) (hR : ER.ω.width = EL.ω.width)
    (hERω : ER.ω = EL.ω.rotate) (hERR : ER.R = rotate EL.R) (hERA : ER.A = rotate EL.A)
    (hm : Prof.span (cellProfile (EL.ω.compose EL.A)).2 =
      Prof.span (cellProfile ((childω EY).compose (childA EY))).2)
    (hS : (cellProfile ((childω EY).compose (childA EY))).2.schur =
      (cellProfile (EL.ω.compose EL.A)).2.schur)
    (hw : a * p + (EL.ω.width + 1) ≤ m + 1) {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (hWL : ∀ n ≤ EL.ω.width, coeff n W = coeff n (jtSeries * gammaPair (EL.ω.compose EL.R)))
    (hWK : ∀ n ≤ EL.ω.width,
      coeff n W = coeff n (jtSeries * gammaPair ((childω EY).compose (childR EY))))
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a * p + (EL.ω.width + 1)))
    (h0Y : constantCoeff (childOf hf EY).U = 1) (h0L : constantCoeff EL.signal = 1)
    (h0R : constantCoeff ER.signal = 1)
    (hloc : LocSeries fpr (a * p + EL.ω.width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) (childOf hf EY).U ∧
      LocSeries fpr (a * p + EL.ω.width) EL.signal ∧
      LocSeries fpr (a * p + EL.ω.width) ER.signal)
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU m LH jtSeries * (childOf hf EY).U - EL.signal * ER.signal))
    (hdir : ∀ x : Fin (EL.ω.width + 1) → Lambda, rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        Direction fpr m (a * p) (lamVec x) D f ∧ EL.Dir D f ∧
          (childOf hf EY).Dir D f ∧ ER.Dir D f)
    (hfree : ∀ x : Fin (EL.ω.width + 1) → Lambda, rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∀ j : Fin (EL.ω.width + 1),
      LetterFree S ((neutralHead EL.ω EL.R p a *ᵥ lamVec x) j +
        (castMat hR (neutralHead ER.ω ER.R p a) *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1) *ᵥ lamVec x) j -
        (castMat hK (childOf hf EY).Bm *ᵥ lamVec x) j)) :
    AgreesOnR0 W (adj (Operators.gram EL.ω.width W) (castMat hK (childOf hf EY).Bm))
      (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1)) := by
  obtain ⟨sK, tK, NK, hωK, hpK, hf2K, hphK, hAK, hRK, -, -, -, -⟩ := childStrip EY
  refine free_action_final_strip hf hfe hc hcS hr EL ER EY hK hR hERω hERR hw hW hWL hWK hLH h0H
    lH cH h0Y h0L h0R hloc hnb ?_ hdir hfree
  have hwK : (childω EY).width = EL.ω.width := (childOf_n hf EY).symm.trans hK
  exact hsum_strip EL.hf2 hωK hpK EL.hω hAK EL.hA hwK hm hS hERω hERA hR

end SkewRestorationClock.Strip
