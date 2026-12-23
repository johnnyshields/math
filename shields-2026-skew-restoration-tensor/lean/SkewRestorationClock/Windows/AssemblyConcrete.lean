/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/AssemblyConcrete.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Windows.Assembly
import SkewRestorationClock.Windows.BordersMatch
import SkewRestorationClock.Windows.BordersInt
import SkewRestorationClock.Windows.BordersLift

/-!
# The blocks of `lem:windows`, concretely

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, proof).

A `Setting` is a source profile `P₁` and a mate profile `P₂` with the occurrences of a large prime
`f` of span `s` (`ProfileOcc`), equal Schur function and proper determinant, and source border spans
congruent to `w` modulo `p`.  The inputs of the borders are explicit series: `winFwd` and `winTurn`
are the forward input `U` and the turned input `U^*` of the board of a window `(W, W')` of rows and
columns placed at `a` with span `m`.  In the mate, `fwd k` is the forward input of the parent
(`k = 0`) or of child `k`, and `turn k` the turned input of child `k` or of the parent end
(`k = r + 1`).

* `MatchingC`: the borders of mate and source are matched, with the mate opening on the pitch grid;
* `ChainHypC`: the end-input products of consecutive nodes agree with one series modulo `f`
  below degree `p`;
* `ChainC`: every forward input agrees with the parent's and every turned input with the first one,
  modulo `f` below degree `p`;
* `InputsC`: the same equalities hold exactly.

`matchingC` and `chainC_of_hyp` and `inputsC_of_chain` are proved; `ConcreteBlocks` names what is
not: the chain hypothesis from the matching, integrality and unit constants, the free form of the
inputs below `p`, and the windows from the inputs.  `windowsBlocks_of_concrete` is the resulting
`WindowsBlocks`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries MvPolynomial

section Inputs

/-- The index in `Fin (m + 1)` of the position `x` of a board placed at `a`. -/
def selIdx (m a x : ℕ) : Fin (m + 1) := ⟨min (x - a) m, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The rows of the board of a window, in increasing order. -/
def selU (m a : ℕ) (W : Finset ℕ) : Fin W.card → Fin (m + 1) := fun i =>
  selIdx m a ((W.sort (· ≤ ·)).getD i 0)

/-- The columns of the board of a window, in increasing order. -/
def selV (m a : ℕ) (W W' : Finset ℕ) : Fin W.card → Fin (m + 1) := fun i =>
  selIdx m a ((W'.sort (· ≤ ·)).getD i 0)

open Classical in
/-- The padded inverse of the board of the window `(W, W')` placed at `a` with span `m`. -/
noncomputable def winInv (m a : ℕ) (W W' : Finset ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField :=
  if h : Function.Injective (selU m a W) ∧ Function.Injective (selV m a W W') then
    paddedInv (mulMat m jtSeries) (selectEquiv (selU m a W) (selV m a W W') h.1 h.2)
  else 0

/-- The forward input `U` of the board of a window. -/
noncomputable def winFwd (m a : ℕ) (W W' : Finset ℕ) : PowerSeries LambdaField :=
  unitU m (winInv m a W W') jtSeries

/-- The turned input `U^*` of the board of a window. -/
noncomputable def winTurn (m a : ℕ) (W W' : Finset ℕ) : PowerSeries LambdaField :=
  unitU m (antiT (winInv m a W W')) jtSeries

/-- The series truncated below degree `p`: only the coefficients below `p` are regular at `f` for
the parent board, whose proper determinant is divisible by `f`. -/
noncomputable def truncP (p : ℕ) (A : PowerSeries LambdaField) : PowerSeries LambdaField :=
  PowerSeries.mk fun n => if n < p then coeff n A else 0

theorem coeff_truncP (p : ℕ) (A : PowerSeries LambdaField) (n : ℕ) :
    coeff n (truncP p A) = if n < p then coeff n A else 0 := by
  simp [truncP]

end Inputs

/-- A source profile and a mate profile with the occurrences of a large prime. -/
structure Setting {n₁ n₂ : ℕ} (p w s : ℕ) (f : Lambda) (P₁ : Profile n₁) (P₂ : Profile n₂) where
  hf : Prime f
  hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s
  hs : 0 < s
  hp : 0 < p
  top_mem : s.toPNat' ∈ f.vars
  hd : pderiv s.toPNat' f ∉ Ideal.span {f}
  O₁ : ProfileOcc P₁ f s
  O₂ : ProfileOcc P₂ f s
  hM : P₁.schur = P₂.schur
  hMne : P₁.schur ∉ Ideal.span {f}
  hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
    (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det
  hsrc : ∀ j ≤ O₁.r, (p : ℤ) ∣ ((O₁.e j : ℤ) - O₁.a j - w)
  hsw : (p : ℤ) ∣ ((s : ℤ) - w)

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- The forward inputs of the mate, truncated below degree `p`: the parent (`k = 0`) and the
children `k = 1, …, r`.  Beyond `r` the series is the constant `1`, so that the side conditions
hold for every index. -/
noncomputable def fwd (k : ℕ) : PowerSeries LambdaField :=
  truncP p (if k = 0 then winFwd (Prof.span P₂) 0 (profRows P₂) (profCols P₂)
  else if k ≤ S.O₂.r then winFwd s (S.O₂.a k)
    (window (OccFlags.Qr (profRows P₂) S.O₂.r S.O₂.e) (S.O₂.a k) (S.O₂.e (k - 1) + 1))
    (window (OccFlags.Qc (profCols P₂) S.O₂.r S.O₂.a) (S.O₂.a k) (S.O₂.e (k - 1) + 1))
  else 1)

/-- The turned inputs of the mate, truncated below degree `p`: the children `k = 1, …, r` and the
parent end `k = r + 1`.  Outside `1 ≤ k ≤ r + 1` the series is the constant `1`. -/
noncomputable def turn (k : ℕ) : PowerSeries LambdaField :=
  truncP p (if k = S.O₂.r + 1 then winTurn (Prof.span P₂) 0 (profRows P₂) (profCols P₂)
  else if 1 ≤ k ∧ k ≤ S.O₂.r then winTurn s (S.O₂.a k)
    (window (OccFlags.Qr (profRows P₂) S.O₂.r S.O₂.e) (S.O₂.a k) (S.O₂.e (k - 1) + 1))
    (window (OccFlags.Qc (profCols P₂) S.O₂.r S.O₂.a) (S.O₂.a k) (S.O₂.e (k - 1) + 1))
  else 1)

/-- **Matching**: the borders of the mate and of the source are matched, with equal numbers of
occurrences, and the mate opens on the pitch grid. -/
def MatchingC : Prop :=
  S.O₁.r = S.O₂.r ∧ Multiset.Rel (Border.Related f) S.O₁.mate.borders S.O₂.mate.borders ∧
    ∀ i ≤ S.O₂.r, (p : ℤ) ∣ (S.O₂.a i : ℤ)

/-- **Chain hypothesis**: the end-input products of consecutive nodes agree with one integral
series modulo `f` below degree `p`. -/
def ChainHypC : Prop :=
  ∃ P : PowerSeries LambdaField, (∀ n, FLoc f (coeff n P)) ∧
    (∀ i, 1 ≤ i → i ≤ S.O₂.r + 1 → ∀ n < p, FSmall f (coeff n (S.fwd (i - 1) * S.turn i - P))) ∧
    (∀ i, 1 ≤ i → i ≤ S.O₂.r → ∀ n < p, FSmall f (coeff n (S.fwd i * S.turn i - P)))

/-- **Chain**: every forward input agrees with the parent's and every turned input with the first
one, modulo `f` below degree `p`. -/
def ChainC : Prop :=
  (∀ i ≤ S.O₂.r, ∀ n < p, FSmall f (coeff n (S.fwd i - S.fwd 0))) ∧
    ∀ i, 1 ≤ i → i ≤ S.O₂.r + 1 → ∀ n < p, FSmall f (coeff n (S.turn i - S.turn 1))

/-- **Inputs**: the directed end inputs of the children and of the parent agree below `p`. -/
def InputsC : Prop :=
  (∀ i ≤ S.O₂.r, ∀ n < p, coeff n (S.fwd i) = coeff n (S.fwd 0)) ∧
    ∀ i, 1 ≤ i → i ≤ S.O₂.r + 1 → ∀ n < p, coeff n (S.turn i) = coeff n (S.turn 1)

/-- **The matching holds** from the data of the setting. -/
theorem matchingC : S.MatchingC := by
  refine ⟨?_, ?_, ?_⟩
  · exact (profiles_match S.hf S.hfs S.hs S.hd S.O₁ S.O₂ S.hM S.hMne S.hP).1
  · exact (profiles_match S.hf S.hfs S.hs S.hd S.O₁ S.O₂ S.hM S.hMne S.hP).2
  · exact profiles_grid S.hf S.hfs S.hs S.hd S.O₁ S.O₂ S.hM S.hMne S.hP S.hsrc S.hsw

/-- Integrality and unit constants of the inputs: the side conditions of the division chain. -/
structure SideC : Prop where
  fwd_loc : ∀ i k, FLoc f (coeff k (S.fwd i))
  turn_loc : ∀ i k, FLoc f (coeff k (S.turn i))
  fwd_const : ∀ i, constantCoeff (S.fwd i) = 1
  turn_const : ∀ i, constantCoeff (S.turn i) = 1

/-- **The division chain** gives `ChainC` from `ChainHypC`. -/
theorem chainC_of_hyp (side : S.SideC) (h : S.ChainHypC) : S.ChainC := by
  obtain ⟨P, hPl, h₁, h₂⟩ := h
  have hd : ∀ n, n < p ↔ n ≤ p - 1 := fun n => by have := S.hp; omega
  have := chain_small S.hf (d := p - 1) (r := S.O₂.r) S.fwd S.turn P side.fwd_loc side.turn_loc
    hPl side.fwd_const side.turn_const
    (fun i hi hir n hn => h₁ i hi hir n ((hd n).2 hn))
    (fun i hi hir n hn => h₂ i hi hir n ((hd n).2 hn))
  exact ⟨fun i hi n hn => this.1 i hi n ((hd n).1 hn),
    fun i hi hir n hn => this.2 i hi hir n ((hd n).1 hn)⟩

/-- **Free form**: the differences of the inputs below `p` have a numerator free of `h_s`. -/
def FreeFormC : Prop :=
  (∀ i ≤ S.O₂.r, ∀ n < p, ∃ a b : Lambda, b ≠ 0 ∧ s.toPNat' ∉ a.vars ∧
    (coeff n (S.fwd i) - coeff n (S.fwd 0)) * algebraMap Lambda LambdaField b =
      algebraMap Lambda LambdaField a) ∧
    ∀ i, 1 ≤ i → i ≤ S.O₂.r + 1 → ∀ n < p, ∃ a b : Lambda, b ≠ 0 ∧ s.toPNat' ∉ a.vars ∧
      (coeff n (S.turn i) - coeff n (S.turn 1)) * algebraMap Lambda LambdaField b =
        algebraMap Lambda LambdaField a

/-- **Congruences below `p` are identities**: `InputsC` from `ChainC` and the free form. -/
theorem inputsC_of_chain (hfree : S.FreeFormC) (h : S.ChainC) : S.InputsC := by
  refine ⟨fun i hi n hn => ?_, fun i hi hir n hn => ?_⟩
  · obtain ⟨a, b, hb, ha, hab⟩ := hfree.1 i hi n hn
    have := h.1 i hi n hn
    have hs' := eq_of_fsmall_sub S.hf S.top_mem ha hb
      (by simpa [map_sub] using hab) (by simpa [map_sub] using this)
    exact hs'
  · obtain ⟨a, b, hb, ha, hab⟩ := hfree.2 i hi hir n hn
    have := h.2 i hi hir n hn
    exact eq_of_fsmall_sub S.hf S.top_mem ha hb (by simpa [map_sub] using hab)
      (by simpa [map_sub] using this)

end Setting

/-- **What is not yet derived.**  `chain_hyp`: the end-input products of consecutive nodes agree
with one integral series modulo `f` (the matched border products, by prefix locality of the inputs
on the concrete selections); `side`: integrality and unit constants of the explicit inputs;
`free`: the differences of the inputs below `p` are quotients free of `h_s`; `windows`: equal
directed inputs below `p` give the first and last `p`-diagonal windows of the diagrams `Y k` of the
children, by the coframe supports. -/
structure ConcreteBlocks (S : Setting p w s f P₁ P₂) (H : Diagram) (Y : ℕ → Diagram) : Prop where
  chain_hyp : S.MatchingC → S.ChainHypC
  side : S.SideC
  free : S.FreeFormC
  windows : S.InputsC → ∀ k ≤ S.O₂.r, WindowsAgree p (Y k) H

/-- **The concrete blocks give `WindowsBlocks`**, with the predicates the matching, the chain and
the inputs of the setting. -/
theorem windowsBlocks_of_concrete (S : Setting p w s f P₁ P₂) {H : Diagram} {Y : ℕ → Diagram}
    (B : ConcreteBlocks S H Y) :
    WindowsBlocks p H {Z | ∃ k ≤ S.O₂.r, Z = Y k} (fun _ => S.MatchingC) (fun _ => S.ChainC)
      (fun _ => S.InputsC) where
  matching := fun _ _ => S.matchingC
  chain_of_matching := fun _ _ hm => S.chainC_of_hyp B.side (B.chain_hyp hm)
  inputs_of_chain := fun _ _ hc => S.inputsC_of_chain B.free hc
  windows_of_inputs := fun Z hZ hi => by
    obtain ⟨k, hk, rfl⟩ := hZ
    exact B.windows hi k hk

end SkewRestorationClock.Windows
