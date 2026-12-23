-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/EndpointNative.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/EndpointNative.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/EndpointNative.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.EndpointLowerFull
import SkewGluing.FoldSupplied.EmptyLift
import SkewRibbonPeriod.Core.LastWindow

/-!
# The native periodicity of the endpoint restriction and the fold at `g ∤ r`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint cap splices and the genuine
gcd-one exit" (`app:boundary`, `ge:endpoint-splice`, `ge:eq:endpoint-native` and the paragraphs after
it).

The restriction chart `J = A_J ∘_κ K` of period `g ∣ δ`, `g ∤ r`, has zero-filled native words
`b = B_K - δ_a`, `c = C_K - δ_0` (for EMPTY, the completed words with value zero at residue zero);
`ge:eq:endpoint-native` says they are `ρ`-periodic on `ℤ/gℤ`, `ρ = r mod g` (`EndpointNative`, proved
as `endpointNative`).  The composite words at positions off the returned residues are the
zero-filled native words (`readB_ord`, `readA_ord`, `read_empty`); the copy relations of the
original mark carry each residue `z` to `z + ρ`, and `shift_core` collects the residues no
interior reading reaches: the initial returned row `a`, read at `a + r`; residue zero, read at the
seam `r`; the target of the row word, read at the seam `v`; and the target residue zero of the
column word, read at `v - a`, whose copy lands on the last joining step.

A `ρ`-periodic word on `ℤ/gℤ` is constant on the residue classes modulo `d = gcd(g, r)`
(`classConst_of_shift`).  At `d ≥ 2` this is the input of the ordinary residue fold, or of the empty
residue fold, applied to `K` and lifted to `J`: an actual proper chart of `J` of period `d`, which
divides `r` and is below `r` (`endpointNativeFold_of_native`).  At `d = 1` the paper reads off
`W = Row_v` and the literal caps `B = D = Row_δ` (`EndpointGcdOneCaps`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- The zero-filled native row word `b = B_K - δ_a` of an inner `K` of period `g` and width `a`. -/
def zeroFilledRow (K : Diagram) (g a z : ℕ) : ℤ := if z ∈ nativeRowSet K g a ∧ z ≠ a then 1 else 0

/-- The zero-filled native column word `c = C_K - δ_0` of an inner `K` of period `g`. -/
def zeroFilledCol (K : Diagram) (g z : ℕ) : ℤ := if z ∈ nativeColSet K g ∧ z ≠ 0 then 1 else 0

/-- **`ge:eq:endpoint-native`** for a chart `κ`: the zero-filled native words of its inner are
`ρ`-periodic on `ℤ/gℤ`, `g` the period of `κ`; for an EMPTY chart, the completed native words with
value zero at residue zero. -/
def ZeroFilledPeriodic (κ : Chart) (ρ : ℕ) : Prop :=
  (κ.ω.W.Nonempty → ∀ z, z < κ.ω.period.toNat →
      zeroFilledRow κ.ω.E κ.ω.period.toNat κ.ω.width ((z + ρ) % κ.ω.period.toNat) =
          zeroFilledRow κ.ω.E κ.ω.period.toNat κ.ω.width z ∧
        zeroFilledCol κ.ω.E κ.ω.period.toNat ((z + ρ) % κ.ω.period.toNat) =
          zeroFilledCol κ.ω.E κ.ω.period.toNat z) ∧
    (κ.ω.W = ∅ → ∀ z, z < κ.ω.period.toNat →
      completedA κ.ω.E 0 ((z + ρ) % κ.ω.period.toNat) = completedA κ.ω.E 0 z ∧
        completedB κ.ω.E 0 ((z + ρ) % κ.ω.period.toNat) = completedB κ.ω.E 0 z)

/-- **`ge:endpoint-splice`, `ge:eq:endpoint-native`.**  The original mark supplies
`X_J(x) = X_J(x + r)`, `Y_J(x) = Y_J(x + r)` for `0 < x < v` and the genuine zero seams at `v`,
`r`; reading both words in the actual restriction chart `J = A_J ∘_κ K` of period `g ∣ δ`, `g ∤ r`,
in the original `00`-seam frame, the zero-filled native words of `K` are `(r mod g)`-periodic, every
residue included. -/
def EndpointNative (L : LandingData) (n : ℕ) : Prop :=
  EndpointHyp L → EndpointSpliceStatement L n →
    ∀ κ : Chart, κ.IsProperLegal → κ.IsChartOf L.μ.E → ¬ κ.ω.case.IsMixed →
      EndpointFrame κ → κ.period ∣ L.δ → ¬ κ.period ∣ L.μ.period →
      ZeroFilledPeriodic κ (L.μ.period.toNat % κ.ω.period.toNat)

/-- **`ge:endpoint-splice`, the case `d = 1`.**  With `gcd(g, r) = 1` both zero-filled native words
are identically zero and `K` is a row; every proper returned row of the original mark maps under
`+r` to a nonreturned zero and every proper returned column to the nonzero native phase `ρ`, so the
original `W` is `Row_v` and both actual caps are `B = D = Row_δ`, with `B* = B`. -/
def EndpointGcdOneCaps (L : LandingData) (n : ℕ) : Prop :=
  EndpointHyp L → EndpointSpliceStatement L n →
    ∀ κ : Chart, κ.IsProperLegal → κ.IsChartOf L.μ.E → ¬ κ.ω.case.IsMixed →
      EndpointFrame κ → κ.period ∣ L.δ → ¬ κ.period ∣ L.μ.period →
      ZeroFilledPeriodic κ (L.μ.period.toNat % κ.ω.period.toNat) →
      Nat.gcd κ.ω.period.toNat L.μ.period.toNat = 1 → LiteralCap L

/-- Iterating a `ρ`-shift on `ℤ/gℤ`. -/
theorem shift_iter {g ρ : ℕ} (hg : 0 < g) {f : ℕ → ℤ} (hf : ∀ z, z < g → f ((z + ρ) % g) = f z) :
    ∀ k z, z < g → f ((z + k * ρ) % g) = f z := by
  intro k
  induction k with
  | zero => intro z hz; simp [Nat.mod_eq_of_lt hz]
  | succ k ih =>
    intro z hz
    have e : (z + (k + 1) * ρ) % g = ((z + k * ρ) % g + ρ) % g := by
      rw [Nat.add_mod ((z + k * ρ) % g), Nat.mod_mod, ← Nat.add_mod]; ring_nf
    rw [e, hf _ (Nat.mod_lt _ hg), ih z hz]

/-- **A `ρ`-periodic word on `ℤ/gℤ` is constant on the classes modulo `gcd(ρ, g)`.** -/
theorem classConst_of_shift {g ρ : ℕ} (hg : 0 < g) {f : ℕ → ℤ}
    (hf : ∀ z, z < g → f ((z + ρ) % g) = f z) :
    ∀ z₁ z₂, z₁ < g → z₂ < g → z₁ % Nat.gcd ρ g = z₂ % Nat.gcd ρ g → f z₁ = f z₂ := by
  set d := Nat.gcd ρ g with hd
  -- the `d`-shift
  have hstep : ∀ z, z < g → f ((z + d) % g) = f z := by
    intro z hz
    rcases Nat.lt_or_ge d g with hlt | hge
    · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd (k := g) (n := ρ) hlt
      have e : (z + d) % g = (z + m * ρ) % g := by
        rw [hd, ← hm, Nat.add_mod z, Nat.mod_mod, ← Nat.add_mod, mul_comm]
      rw [e, shift_iter hg hf m z hz]
    · have hdg : d = g := le_antisymm (Nat.le_of_dvd hg (Nat.gcd_dvd_right _ _)) hge
      rw [hdg, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
  have hiter : ∀ j z, z < g → f ((z + j * d) % g) = f z := shift_iter hg hstep
  intro z₁ z₂ h₁ h₂ hmod
  wlog hle : z₁ ≤ z₂ generalizing z₁ z₂
  · exact (this z₂ z₁ h₂ h₁ hmod.symm (by omega)).symm
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right _ hg
  obtain ⟨j, hj⟩ : d ∣ z₂ - z₁ := (Nat.modEq_iff_dvd' hle).mp hmod
  have e : z₂ = z₁ + j * d := by rw [mul_comm]; omega
  rw [← hiter j z₁ h₁, ← e, Nat.mod_eq_of_lt h₂]

/-- A word constant on the classes modulo `d` off one class makes the native set full or empty on
every other class. -/
theorem fullOrEmptyOff_of_classConst {S : Finset ℕ} {g d ex : ℕ} {f : ℕ → ℤ} (hdg : d ∣ g)
    (hd : 0 < d) (hf : ∀ z, z < g → z % d ≠ ex % d → (f z = 1 ↔ z ∈ S))
    (hc : ∀ z₁ z₂, z₁ < g → z₂ < g → z₁ % d = z₂ % d → f z₁ = f z₂) :
    FullOrEmptyOff S d g ex := by
  intro ρ hρ hne
  have hlt : ∀ j, j < g / d → j * d + ρ < g := by
    intro j hj
    obtain ⟨M, rfl⟩ := hdg
    rw [Nat.mul_div_cancel_left M hd] at hj
    nlinarith
  have hcls : ∀ j, (j * d + ρ) % d = ρ := by
    intro j; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hρ]
  by_cases h0 : ∀ j, j < g / d → j * d + ρ ∉ S
  · exact Or.inr h0
  · left
    push Not at h0
    obtain ⟨j₀, hj₀, hmem⟩ := h0
    intro j hj
    have hne' : ∀ j, (j * d + ρ) % d ≠ ex % d := fun j => by rw [hcls j]; exact hne
    have h1 : f (j₀ * d + ρ) = 1 := (hf _ (hlt j₀ hj₀) (hne' j₀)).2 hmem
    have h2 := hc (j * d + ρ) (j₀ * d + ρ) (hlt j hj) (hlt j₀ hj₀) (by rw [hcls, hcls])
    exact (hf _ (hlt j hj) (hne' j)).1 (h2.trans h1)

/-! ### Reading the words of a composite in the endpoint frame -/

section Reading

open MarkedInner

variable {ω : MarkedInner} {D : Diagram}

/-- A position `j g + a'` of a composite of span `N_D g + w` lies in a valid class. -/
theorem validClass_of_lt (hD : IsConnectedSkew D) {g w j a' : ℕ} (hwg : w < g)
    (hy : j * g + a' < span D * g + w) :
    ValidClass (minContent D) (maxContent D) (w : ℤ) (minContent D + j) a' := by
  have hspD := span_eq_of_isConnectedSkew hD
  have hjS : j ≤ span D := by
    by_contra h
    have := Nat.mul_le_mul_right g (show span D + 1 ≤ j by omega)
    rw [add_mul, one_mul] at this
    omega
  rcases hjS.lt_or_eq with h | h
  · exact Or.inl ⟨by omega, by omega⟩
  · subst h
    refine Or.inr ⟨by omega, ?_⟩
    have : a' < w := by omega
    exact_mod_cast this

theorem zeroFilledRow_eq {K : Diagram} {g a z : ℕ} (ha : 1 ≤ a) (hz : z < g) (hza : z ≠ a)
    (hb : 1 ≤ z → wordB K z = 0 ∨ wordB K z = 1) :
    zeroFilledRow K g a z = if z = 0 then 0 else wordB K z := by
  unfold zeroFilledRow nativeRowSet
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
  by_cases h0 : z = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_right]
    rintro ⟨h1 | ⟨-, h2, -⟩, -⟩ <;> omega
  · rw [ite_eq_right h0]
    rcases hb (by omega) with h | h
    · rw [h, ite_eq_right]
      rintro ⟨h1 | ⟨-, -, h2⟩, h3⟩
      · exact h3 h1
      · norm_num at h2
    · rw [h, ite_eq_left]
      exact ⟨Or.inr ⟨hz, by omega, rfl⟩, hza⟩

theorem zeroFilledCol_eq {K : Diagram} {g z : ℕ} (hz : z < g)
    (hb : 1 ≤ z → wordA K z = 0 ∨ wordA K z = 1) :
    zeroFilledCol K g z = if z = 0 then 0 else wordA K z := by
  unfold zeroFilledCol nativeColSet
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
  by_cases h0 : z = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_right]
    rintro ⟨-, h⟩; exact h rfl
  · rw [ite_eq_right h0]
    rcases hb (by omega) with h | h
    · rw [h, ite_eq_right]
      rintro ⟨h1 | ⟨-, -, h2⟩, h3⟩
      · exact h0 h1
      · norm_num at h2
    · rw [h, ite_eq_left]
      exact ⟨Or.inr ⟨hz, by omega, rfl⟩, h0⟩

/-- At a type-(a) mark with phases `(a, 0)`, the southeast word of the composite at a position
off the returned residue `a` is the zero-filled native row word. -/
theorem readB_ord (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hca : ω.case = .a)
    (hph : ω.IsPhases (ω.width : ℤ) 0) {y : ℕ} (hy1 : 1 ≤ y) (hy : y < span (ω.compose D))
    (hya : y % ω.period.toNat ≠ ω.width) :
    wordB (ω.compose D) y = zeroFilledRow ω.E ω.period.toNat ω.width (y % ω.period.toNat) := by
  set g := ω.period.toNat with hg
  have hgc : ((g : ℕ) : ℤ) = ω.period := hl.1.period_toNat_cast
  have hwg := hl.width_lt_period
  have hw1 := hl.width_pos
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hg0 : 0 < g := by omega
  have hsp := hl.span_compose_nat hD
  have hwd := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  simp only [Int.toNat_natCast, Int.toNat_zero] at hwd
  have hy' := Nat.div_add_mod' y g
  have ha' := Nat.mod_lt y hg0
  generalize y / g = j at hy'
  generalize hA : y % g = a' at hy' ha' hya ⊢
  have hv := validClass_of_lt hD (g := g) (w := ω.width) (j := j) (by omega)
    (by rw [hy', ← hsp]; exact hy)
  have hJ : (a' : ℤ) = 0 → minContent D + 1 ≤ minContent D + (j : ℤ) := by
    intro h0
    have : a' = 0 := by exact_mod_cast h0
    rcases Nat.eq_zero_or_pos j with hj | hj
    · rw [hj, zero_mul] at hy'; omega
    · omega
  have key := MarkedInner.IsLegalNonempty.wordB_generic hl hD hca hph (J := minContent D + j)
    (a := a') (by positivity)
    (by omega) (by rw [hwz]; exact hv) hJ (by exact_mod_cast hya)
  have epos : (minContent D + (j : ℤ) - minContent D) * ω.period + (a' : ℤ) = (y : ℤ) := by
    rw [← hgc, ← hy']; push_cast; ring
  rw [epos] at key
  rw [key, zeroFilledRow_eq (by omega) ha' hya (fun h => (hwd.words.bits a' h (by omega)).2)]
  by_cases h0 : a' = 0
  · simp [h0]
  · have hne : (a' : ℤ) ≠ 0 := by exact_mod_cast h0
    rw [ite_eq_right hne, ite_eq_right h0, wordB_E]

/-- At a type-(a) mark with phases `(a, 0)`, the northwest word of the composite at a position
off residue zero is the zero-filled native column word. -/
theorem readA_ord (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hca : ω.case = .a)
    (hph : ω.IsPhases (ω.width : ℤ) 0) {y : ℕ} (hy : y < span (ω.compose D))
    (hy0 : y % ω.period.toNat ≠ 0) :
    wordA (ω.compose D) y = zeroFilledCol ω.E ω.period.toNat (y % ω.period.toNat) := by
  set g := ω.period.toNat with hg
  have hgc : ((g : ℕ) : ℤ) = ω.period := hl.1.period_toNat_cast
  have hwg := hl.width_lt_period
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hg0 : 0 < g := by omega
  have hsp := hl.span_compose_nat hD
  have hwd := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  simp only [Int.toNat_natCast, Int.toNat_zero] at hwd
  have hy' := Nat.div_add_mod' y g
  have ha' := Nat.mod_lt y hg0
  generalize y / g = j at hy'
  generalize hA : y % g = a' at hy' ha' hy0 ⊢
  have hv := validClass_of_lt hD (g := g) (w := ω.width) (j := j) (by omega)
    (by rw [hy', ← hsp]; exact hy)
  have hne : (a' : ℤ) ≠ 0 := by exact_mod_cast hy0
  have key := MarkedInner.IsLegalNonempty.wordA_generic hl hD hca hph (J := minContent D + j)
    (a := a') (by positivity)
    (by omega) (by rw [hwz]; exact hv) (fun h => absurd h hne) hne
  have epos : (minContent D + (j : ℤ) - minContent D) * ω.period + (a' : ℤ) = (y : ℤ) := by
    rw [← hgc, ← hy']; push_cast; ring
  rw [epos] at key
  rw [key, zeroFilledCol_eq ha' (fun h => (hwd.words.bits a' h (by omega)).1), ite_eq_right hne,
    ite_eq_right hy0, wordA_E]

/-- At an empty mark, both words of the composite at a position off residue zero are the
completed native words. -/
theorem read_empty (hl : ω.IsLegalEmpty) (hD : IsConnectedSkew D) {y : ℕ} (hy1 : 1 ≤ y)
    (hy : y < span (ω.compose D)) (hy0 : y % ω.period.toNat ≠ 0) :
    wordA (ω.compose D) y = completedA ω.E 0 (y % ω.period.toNat) ∧
      wordB (ω.compose D) y = completedB ω.E 0 (y % ω.period.toNat) := by
  set g := ω.period.toNat with hg
  have hgc : ((g : ℕ) : ℤ) = ω.period := hl.1.period_toNat_cast
  have hq := hl.period_pos
  have hg0 : 0 < g := by omega
  obtain ⟨pA, pB⟩ := hl.periodExcept hD
  have ha' := Nat.mod_lt y hg0
  set a' := y % g
  have hspc : (1 : ℕ) ≤ span (ω.compose D) := by omega
  -- reduce to the first copy
  have red : ∀ j : ℕ, j * g + a' < span (ω.compose D) →
      wordA (ω.compose D) ((j * g + a' : ℕ) : ℤ) = wordA (ω.compose D) (a' : ℤ) ∧
        wordB (ω.compose D) ((j * g + a' : ℕ) : ℤ) = wordB (ω.compose D) (a' : ℤ) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hlt
      have hlt' : j * g + a' < span (ω.compose D) := by
        have : (j + 1) * g = j * g + g := by ring
        omega
      obtain ⟨i1, i2⟩ := ih hlt'
      have hmem : ((j * g + a' : ℕ) : ℤ) ∈ Finset.Icc (1 : ℤ)
          (((span (ω.compose D) - 1 : ℕ) : ℤ) - (g : ℤ)) := by
        have : (j + 1) * g = j * g + g := by ring
        rw [Finset.mem_Icc]; constructor
        · have : 1 ≤ a' := by omega
          push_cast; omega
        · push_cast; omega
      have hres : ((j * g + a' : ℕ) : ℤ) % (g : ℤ) ∉ ({0} : Finset ℤ) := by
        rw [Finset.mem_singleton]
        push_cast
        rw [show (j : ℤ) * g + a' = a' + g * j by ring, Int.add_mul_emod_self_left]
        rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha')]
        exact_mod_cast hy0
      have e : ((j * g + a' : ℕ) : ℤ) + (g : ℤ) = (((j + 1) * g + a' : ℕ) : ℤ) := by
        push_cast; ring
      have q1 := pA _ hmem hres
      have q2 := pB _ hmem hres
      rw [e] at q1 q2
      exact ⟨q1.symm.trans i1, q2.symm.trans i2⟩
  have hy' := Nat.div_add_mod' y g
  obtain ⟨r1, r2⟩ := red (y / g) (by rw [hy']; exact hy)
  rw [hy'] at r1 r2
  have hfirst := SmallOverlap.wordAB_compose_first hl.1 hD (k := a') (by omega) (by omega)
  unfold completedA completedB
  simp only [hy0, ite_false]
  exact ⟨r1.trans hfirst.1, r2.trans hfirst.2⟩

end Reading

/-- **The residue bookkeeping of `ge:eq:endpoint-native`.**  A word `W` of `J`, read by `b` on
`ℤ/gℤ` off one exceptional residue `e` where `b` vanishes, and copied by `+r` on `(0, v)`: with the
initial witness for `e + r` and the target witness for the residue sent to `e`, and the seam at `r`
for residue zero, `b` is `(r mod g)`-periodic. -/
theorem shift_core {g r v e : ℕ} {W b : ℕ → ℤ} (hg : 0 < g) (hgv : g ≤ v) (hvr : v < r)
    (he : e < g) (hbe : b e = 0)
    (hread : ∀ y, 1 ≤ y → y < r + v → y % g ≠ e → W y = b (y % g))
    (hcopy : ∀ x, 1 ≤ x → x < v → W (x + r) = W x)
    (hb0 : e ≠ 0 → b 0 = 0) (hWr : W r = 0)
    (hsrc : ∃ y, 1 ≤ y ∧ y < r + v ∧ y % g = (e + r) % g ∧ W y = 0)
    (htgt : ∃ y, 1 ≤ y ∧ y < r + v ∧ (y + r) % g = e ∧ W y = 0) :
    ∀ z, z < g → b ((z + r % g) % g) = b z := by
  intro z hz
  have hz' : (z + r % g) % g = (z + r) % g := by
    rw [Nat.add_mod z r, Nat.mod_eq_of_lt hz]
  rw [hz']
  have hz'' := Nat.mod_lt (z + r) hg
  by_cases hze : z = e
  · subst hze
    by_cases h : (z + r) % g = z
    · rw [h]
    · obtain ⟨y, h1, h2, h3, h4⟩ := hsrc
      rw [hbe, ← h3, ← hread y h1 h2 (by rw [h3]; exact h), h4]
  by_cases hze' : (z + r) % g = e
  · obtain ⟨y, h1, h2, h3, h4⟩ := htgt
    have hyz : y % g = z := by
      have m : y + r ≡ z + r [MOD g] := by
        unfold Nat.ModEq; rw [h3, hze']
      have := Nat.ModEq.add_right_cancel' r m
      unfold Nat.ModEq at this
      rw [this, Nat.mod_eq_of_lt hz]
    rw [hze', hbe, ← hyz, ← hread y h1 h2 (by rw [hyz]; exact hze), h4]
  rcases Nat.eq_zero_or_pos z with h0 | h0
  · subst h0
    have hrg : r % g = (0 + r) % g := by rw [zero_add]
    rw [hb0 (Ne.symm hze), ← hWr, hread r (by omega) (by omega) (by rw [hrg]; exact hze'), hrg]
  · have e1 := hread z (by omega) (by omega) (by rw [Nat.mod_eq_of_lt hz]; exact hze)
    have e2 := hread (z + r) (by omega) (by omega) hze'
    rw [Nat.mod_eq_of_lt hz] at e1
    rw [← e2, hcopy z (by omega) (by omega), e1]

/-- **`ge:eq:endpoint-native`.**  Reading both words of `J` in the restriction chart, with the copy
relations and zero seams of the original endpoint mark, every residue included. -/
theorem endpointNative (L : LandingData) (n : ℕ) : EndpointNative L n := by
  intro hy hph κ k1 k2 k3 kf k4 k5
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hy.nonempty⟩
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hy.case_a hy.contacts
  simp only [Int.toNat_natCast, Int.toNat_zero] at hw
  obtain ⟨-, hδ0, hδv, hvr⟩ := hy.shiftNat_eq
  set r := L.μ.period.toNat with hr
  set v := L.μ.width with hv
  set g := κ.ω.period.toNat with hg
  have hrc : ((r : ℕ) : ℤ) = L.μ.period := L.legal.period_toNat_cast
  have hgc : ((g : ℕ) : ℤ) = κ.ω.period := k1.2.2.2.period_toNat_cast
  have hspan : (span L.μ.E : ℤ) = (r : ℤ) + v := by
    have := hl.span_eq; rw [hrc]; exact this
  have hκpos : 0 < κ.ω.period := k1.2.2.2.period_pos
  have hgδ : κ.ω.period ≤ L.δ := Int.le_of_dvd hδ0 k4
  have hg0 : 0 < g := by omega
  have hgv : g ≤ v := by omega
  have hvr' : v < r := by omega
  have hD : IsConnectedSkew κ.D := k1.1
  obtain ⟨u, hu⟩ := k2
  have hpar : κ.parent = κ.ω.compose κ.D := rfl
  have hPc : IsConnectedSkew κ.parent := k1.2.2.2.isConnectedSkew_compose hD
  have hspP : span κ.parent = r + v := by
    have : (span κ.parent : ℤ) = (r : ℤ) + v := by rw [← hspan, hu, span_translate]
    exact_mod_cast this
  have hspC : span (κ.ω.compose κ.D) = r + v := hspP
  -- the words of `J` are those of the parent of `κ`
  have trA : ∀ y : ℕ, 1 ≤ y → y < r + v → wordA L.μ.E y = wordA κ.parent y := fun y h1 h2 => by
    rw [hu]; exact wordA_translate hPc u (by exact_mod_cast h1) (by rw [hspP]; exact_mod_cast h2)
  have trB : ∀ y : ℕ, 1 ≤ y → y < r + v → wordB L.μ.E y = wordB κ.parent y := fun y h1 h2 => by
    rw [hu]; exact wordB_translate hPc u (by exact_mod_cast h1) (by rw [hspP]; exact_mod_cast h2)
  -- the copy relations and seams of the original mark
  have cA : ∀ x : ℕ, 1 ≤ x → x < v →
      (fun k : ℕ => wordA L.μ.E k) (x + r) = (fun k : ℕ => wordA L.μ.E k) x := by
    intro x h1 h2
    have := hw.copyA x h1 h2
    simp only [show x ≠ 0 by omega, ite_false, sub_zero] at this
    rw [add_comm]; exact this
  have cB : ∀ x : ℕ, 1 ≤ x → x < v →
      (fun k : ℕ => wordB L.μ.E k) (x + r) = (fun k : ℕ => wordB L.μ.E k) x := by
    intro x h1 h2
    have := hw.copyB x h1 h2
    simp only [show x ≠ v by omega, ite_false, add_zero] at this
    rw [add_comm]; exact this
  have hAr : wordA L.μ.E (r : ℤ) = 0 := by have := hw.A_r; simpa using this
  have hBr : wordB L.μ.E (r : ℤ) = 0 := hw.B_r
  have hAv : wordA L.μ.E (v : ℤ) = 0 := hw.A_v
  have hBv : wordB L.μ.E (v : ℤ) = 0 := by have := hw.B_v; simpa using this
  rcases kf with ⟨hca, hW, hph'⟩ | hW
  · -- type (a) with phases `(a, 0)`
    have hκl : κ.ω.IsLegalNonempty := ⟨k1.2.2.2, hW⟩
    have hκw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hκl hca hph'
    simp only [Int.toNat_natCast, Int.toNat_zero] at hκw
    set a := κ.ω.width with ha
    have hwzκ : κ.ω.widthZ = (a : ℤ) := rfl
    have hag : a < g := by have := hκl.width_lt_period; omega
    have ha1 : 1 ≤ a := by have := hκl.width_pos; omega
    have hsc0 := hκl.span_compose_nat hD
    rw [hspC] at hsc0
    have hsc : r + v = span κ.D * g + a := hsc0
    refine ⟨fun _ => ?_, fun h => absurd h (Finset.nonempty_iff_ne_empty.1 hW)⟩
    intro z hz
    refine ⟨shift_core (W := fun k : ℕ => wordB L.μ.E k)
      (b := zeroFilledRow κ.ω.E g a) hg0 hgv hvr' hag (e := a) ?_ ?_ cB
      (fun _ => ?_) hBr ?_ ?_ z hz, shift_core (W := fun k : ℕ => wordA L.μ.E k)
      (b := zeroFilledCol κ.ω.E g) hg0 hgv hvr' hg0 (e := 0) ?_ ?_ cA (fun h => absurd rfl h) hAr
      ?_ ?_ z hz⟩
    · unfold zeroFilledRow; simp
    · intro y h1 h2 h3
      rw [trB y h1 h2]; exact readB_ord hκl hD hca hph' h1 (by rw [hspC]; exact h2) h3
    · unfold zeroFilledRow nativeRowSet
      rw [ite_eq_right]
      rintro ⟨hm, -⟩
      rcases Finset.mem_insert.1 hm with h | h
      · omega
      · simp at h
    · -- the initial returned row `a` is zero, copied to `a + r`
      refine ⟨a + r, by omega, by omega, rfl, ?_⟩
      have e1 := cB a ha1 (by omega)
      simp only at e1
      rw [e1, trB a ha1 (by omega), hpar,
        (SmallOverlap.wordAB_compose_first k1.2.2.2 hD (k := a) (by omega) (by omega)).2]
      exact hκw.capB
    · -- the target residue is read at the seam `v`
      refine ⟨v, by omega, by omega, ?_, hBv⟩
      rw [add_comm, hsc, show span κ.D * g + a = a + g * span κ.D by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hag]
    · unfold zeroFilledCol; simp
    · intro y h1 h2 h3
      rw [trA y h1 h2]; exact readA_ord hκl hD hca hph' (by rw [hspC]; exact h2) h3
    · refine ⟨r, by omega, by omega, by rw [zero_add], hAr⟩
    · -- the target residue zero is read at `v - a`, copied to the last joining step
      refine ⟨v - a, by omega, by omega, ?_, ?_⟩
      · have : v - a + r = span κ.D * g := by omega
        rw [this, Nat.mul_mod_left]
      · have e1 := cA (v - a) (by omega) (by omega)
        simp only at e1
        have hpos : v - a + r = span κ.D * g := by omega
        rw [← e1, hpos, trA _ (by omega) (by omega), hpar]
        have hlast := SkewRibbonPeriod.wordA_compose_last k1.2.2.2 hD (k := κ.ω.period)
          (by have := hκl.width_lt_period; omega) (by omega)
        have e2 : ((span κ.D : ℤ) - 1) * κ.ω.period + κ.ω.period = ((span κ.D * g : ℕ) : ℤ) := by
          push_cast; rw [show (g : ℤ) = κ.ω.period from hgc]; ring
        rw [e2] at hlast
        rw [hlast, ← hgc]
        have := hκw.A_r
        simp only [Nat.one_le_iff_ne_zero, ne_eq, not_true_eq_false, ite_false] at this
        exact this
  · -- EMPTY
    have hκl : κ.ω.IsLegalEmpty := ⟨k1.2.2.2, hW⟩
    have hsc : span κ.parent = span κ.D * g := by
      have := hκl.span_compose_eq hD
      rw [← span_eq_of_isConnectedSkew hD, ← hgc] at this
      exact_mod_cast this
    rw [hspP] at hsc
    refine ⟨fun h => absurd hW (Finset.nonempty_iff_ne_empty.1 h), fun _ => ?_⟩
    intro z hz
    have hmod : (v + r) % g = 0 := by rw [add_comm, hsc, Nat.mul_mod_left]
    refine ⟨shift_core (W := fun k : ℕ => wordA L.μ.E k) (b := completedA κ.ω.E 0)
      hg0 hgv hvr' hg0 (e := 0) ?_ ?_ cA
      (fun h => absurd rfl h) hAr ⟨r, by omega, by omega, by rw [zero_add], hAr⟩
      ⟨v, by omega, by omega, hmod, hAv⟩ z hz,
      shift_core (W := fun k : ℕ => wordB L.μ.E k) (b := completedB κ.ω.E 0)
      hg0 hgv hvr' hg0 (e := 0) ?_ ?_ cB
      (fun h => absurd rfl h) hBr ⟨r, by omega, by omega, by rw [zero_add], hBr⟩
      ⟨v, by omega, by omega, hmod, hBv⟩ z hz⟩
    · rfl
    · intro y h1 h2 h3
      rw [trA y h1 h2]; exact (read_empty hκl hD h1 (by rw [hspC]; exact h2) h3).1
    · rfl
    · intro y h1 h2 h3
      rw [trB y h1 h2]; exact (read_empty hκl hD h1 (by rw [hspC]; exact h2) h3).2

/-- **`ge:endpoint-splice`, from `ge:eq:endpoint-native` through the fold at `g ∤ r`.**  At
`d = gcd(g, r) ≥ 2` the ordinary residue fold (type (a)) or the empty residue fold (EMPTY) applied
to `K` and lifted to `J` gives an actual proper chart of `J` of period `d ∣ r`, `d < r`; at `d = 1`
the literal caps of `EndpointGcdOneCaps`. -/
theorem endpointNativeFold_of_native (L : LandingData) (n : ℕ) (hN : EndpointNative L n)
    (hC : EndpointGcdOneCaps L n) : EndpointNativeFold L n := by
  intro hy hph κ k1 k2 k3 kf k4 k5
  have hP := hN hy hph κ k1 k2 k3 kf k4 k5
  set g := κ.ω.period.toNat with hg
  set r := L.μ.period.toNat with hr
  have hκpos : 0 < κ.period := k1.2.2.2.period_pos
  have hgZ : ((g : ℕ) : ℤ) = κ.period := Int.toNat_of_nonneg hκpos.le
  have hrZ : ((r : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg L.legal.period_pos.le
  have hg0 : 0 < g := by omega
  obtain ⟨-, hδ0, hδv, hvr⟩ := hy.shiftNat_eq
  have hgδ : κ.period ≤ L.δ := Int.le_of_dvd hδ0 k4
  set d := Nat.gcd g r with hd
  have hdρ : Nat.gcd (r % g) g = d := by rw [hd, ← Nat.gcd_rec]
  by_cases hd1 : d = 1
  · exact Or.inr (hC hy hph κ k1 k2 k3 kf k4 k5 hP hd1)
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hg0
  have hd2 : 2 ≤ d := by omega
  have hdg : d ∣ g := Nat.gcd_dvd_left _ _
  have hdr : d ∣ r := Nat.gcd_dvd_right _ _
  have hdlt : d < g := by
    rcases (Nat.le_of_dvd hg0 hdg).lt_or_eq with h | h
    · exact h
    · exfalso; apply k5
      rw [← hgZ, ← hrZ]
      have : g ∣ r := by rw [← h]; exact hdr
      exact_mod_cast this
  have hconcl : ∀ χ' : Chart, χ'.IsProperLegal → χ'.IsChartOf L.μ.E → χ'.period = (d : ℤ) →
      EndpointSpliceConclusion L ∨ LiteralCap L := by
    intro χ' h1 h2 h3
    refine Or.inl (Or.inr ⟨χ', h1, h2, ?_, ?_⟩)
    · rw [h3, ← hrZ]; exact_mod_cast hdr
    · rw [h3]
      have : ((d : ℕ) : ℤ) < g := by exact_mod_cast hdlt
      omega
  rcases kf with ⟨hca, hW, hph'⟩ | hW
  · -- type (a): the ordinary residue fold
    have hper := hP.1 hW
    have hrow := classConst_of_shift (f := fun z => zeroFilledRow κ.ω.E g κ.ω.width z) hg0
      (fun z hz => (hper z hz).1)
    have hcol := classConst_of_shift (f := fun z => zeroFilledCol κ.ω.E g z) hg0
      (fun z hz => (hper z hz).2)
    rw [hdρ] at hrow hcol
    have hB : FullOrEmptyOff (nativeRowSet κ.ω.E g ((κ.ω.width : ℤ)).toNat) d g
        ((κ.ω.width : ℤ)).toNat := by
      simp only [Int.toNat_natCast]
      refine fullOrEmptyOff_of_classConst hdg hd0 (fun z hz hne => ?_) hrow
      have hza : z ≠ κ.ω.width := fun h => hne (by rw [h])
      unfold zeroFilledRow; simp only [hza, ne_eq, not_false_eq_true, and_true]
      split_ifs with h <;> simp [h]
    have hC' : FullOrEmptyOff (nativeColSet κ.ω.E g) d g ((0 : ℤ)).toNat := by
      simp only [Int.toNat_zero]
      refine fullOrEmptyOff_of_classConst hdg hd0 (fun z hz hne => ?_) hcol
      have hz0 : z ≠ 0 := fun h => hne (by rw [h])
      unfold zeroFilledCol; simp only [hz0, ne_eq, not_false_eq_true, and_true]
      split_ifs with h <;> simp [h]
    obtain ⟨χ', ψ, μ, γ, u, -, -, -, h1, h2, -, h3, -⟩ :=
      ordinary_fold_lift k1 k2 hca hW hph' hd2 hdg hdlt hB hC'
    exact hconcl χ' h1 h2 h3
  · -- EMPTY: the empty residue fold
    have hper := hP.2 hW
    have hE : IsConnectedSkew κ.ω.E := k1.2.2.2.1.1
    have hspan : span κ.ω.E = g := by
      have hm : κ.ω = emptyMarkH κ.ω.E := k1.eq_emptyMarkH hW
      have e1 : κ.ω.period = (span κ.ω.E : ℤ) := by
        rw [hm]; exact OrdinaryFold.emptyMarkH_period hE
      have : ((span κ.ω.E : ℕ) : ℤ) = ((g : ℕ) : ℤ) := by rw [← e1, hgZ]; rfl
      exact_mod_cast this
    have hA := classConst_of_shift (f := fun z => completedA κ.ω.E 0 z) hg0
      (fun z hz => (hper z hz).1)
    have hB := classConst_of_shift (f := fun z => completedB κ.ω.E 0 z) hg0
      (fun z hz => (hper z hz).2)
    rw [hdρ] at hA hB
    have hmod : ∀ k, d ≤ k → (k - d) % d = k % d := fun k hk => by
      conv_rhs => rw [show k = k - d + d by omega]
      rw [Nat.add_mod_right]
    obtain ⟨χ', ψ, μ, γ, u, -, -, -, -, -, h1, h2, -, h3, -⟩ :=
      empty_fold_lift k1 k2 hW hd2 (by rw [hspan]; exact hdlt) (by rw [hspan]; exact hdg)
        (Or.inl rfl)
        (fun k hk1 hk2 => hA k (k - d) (by omega) (by omega) (hmod k hk1).symm)
        (fun k hk1 hk2 => hB k (k - d) (by omega) (by omega) (hmod k hk1).symm)
    exact hconcl χ' h1 h2 h3

/-- **`ge:endpoint-splice`**, with lower FULL, the case `g ∣ r`, the fold at `d ≥ 2` and the
gcd-one exit discharged. -/
theorem endpoint_splice_native (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) (hJ : SkewRibbonPeriod.JointBelow n)
    (hP : EndpointRestrictionProducer L n) (hC : EndpointGcdOneCaps L n) :
    EndpointSpliceConclusion L :=
  endpoint_splice_steps L n hy hph hJ hP (endpointNativeFold_of_native L n (endpointNative L n) hC)

end SkewRibbonRecognition
