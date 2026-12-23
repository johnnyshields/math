-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/EndpointRowCap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/EndpointRowCap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/EndpointRowCap.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.EndpointNative
import SkewRibbonRecognition.Endpoints.EndWindows

/-!
# The literal row cap at `gcd(g, r) = 1`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint cap splices and the genuine
gcd-one exit" (`app:boundary`, `ge:endpoint-splice`, the case `d = 1` of the fold after
`ge:eq:endpoint-native`).

At `d = gcd(g, r) = 1` a `ρ`-periodic word on `ℤ/gℤ` is constant, so both zero-filled native words
of `K` vanish (`zeroFilled_eq_zero`).  Every proper returned row or column of the original mark is
then carried by `+r` to a nonreturned position, where the word is zero, so both words of `J` vanish
on `(0, v)` (`words_zero_of_coprime`); on that range they are the words of `W`, which is therefore
`Row_v`.  Both caps are content windows of `W`, so `B = D = Row_δ` up to translation, and the beta
diagram of a row is fixed by the half-turn (`rotN_eq_of_cols`).  This proves `EndpointGcdOneCaps`
(`endpointGcdOneCaps`), and with it `ge:endpoint-splice` is conditional on
`EndpointRestrictionProducer` alone (`endpoint_splice_producer`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewCoframeRigidity SkewRibbonRecognition.Comparison
  SkewRibbonRecognition.Endpoints BetaRotation

/-- Two beta diagrams with the same rows and columns are equal. -/
theorem betaDiagram_ext {n : ℕ} {D E : SkewCofactorIndependence.BetaDiagram n}
    (hr : D.row = E.row) (hc : D.col = E.col) : D = E := by
  obtain ⟨r1, c1, _, _, _⟩ := D
  obtain ⟨r2, c2, _, _, _⟩ := E
  simp only at hr hc
  subst hr; subst hc; rfl

/-- **A normalized beta diagram with no column value inside `(0, row 0)` is a single row, fixed by
the half-turn.** -/
theorem rotN_eq_of_cols {n : ℕ} (D : SkewCofactorIndependence.BetaDiagram (n + 1)) (hN : IsNorm D)
    (h : ∀ x : ℤ, 0 < x → x < D.row 0 → (betaWord D x).1 = 0) : rotN D = D := by
  classical
  have hcol : ∀ i, D.col i = 0 := by
    intro i
    have h1 : D.col (Fin.last n) ≤ D.col i := D.col_strictAnti.antitone (Fin.le_last i)
    have h2 : D.col i < D.row i := D.row_nonempty i
    have h3 : D.row i ≤ D.row 0 := D.row_strictAnti.antitone (Fin.zero_le i)
    have hN' : D.col (Fin.last n) = 0 := hN
    by_contra hne
    have := h (D.col i) (by omega) (by omega)
    unfold betaWord at this
    simp only at this
    rw [ite_eq_left ⟨i, rfl⟩] at this
    exact one_ne_zero this
  have hn : n = 0 := by
    by_contra hn
    have := D.col_strictAnti (show (0 : Fin (n + 1)) < Fin.last n by
      rw [Fin.lt_def]; simp only [Fin.val_zero, Fin.val_last]; omega)
    rw [hcol, hcol] at this
    exact lt_irrefl _ this
  subst hn
  refine betaDiagram_ext (funext fun i => ?_) (funext fun i => ?_)
  · have hi : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
    subst hi
    change D.row 0 - D.col (0 : Fin (0 + 1)).rev = D.row 0
    rw [hcol]; ring
  · have hi : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
    subst hi
    have hrev : (0 : Fin (0 + 1)).rev = 0 := Fin.ext (by simp)
    change D.row 0 - D.row (0 : Fin (0 + 1)).rev = D.col 0
    rw [hcol, hrev]; ring

/-- At `gcd(ρ, g) = 1` a `ρ`-periodic word on `ℤ/gℤ` vanishing at one residue vanishes. -/
theorem zero_of_shift_coprime {g ρ e : ℕ} (hg : 0 < g) (he : e < g) {f : ℕ → ℤ}
    (hf : ∀ z, z < g → f ((z + ρ) % g) = f z) (hcop : Nat.gcd ρ g = 1) (hfe : f e = 0) :
    ∀ z, z < g → f z = 0 := by
  intro z hz
  rw [← hfe]
  exact classConst_of_shift hg hf z e hz he (by rw [hcop, Nat.mod_one, Nat.mod_one])

/-- `(a + ρ) mod g ≠ a` for `0 < ρ < g`. -/
theorem add_mod_ne_self {a ρ g : ℕ} (ha : a < g) (hρ0 : 0 < ρ) (hρ : ρ < g) :
    (a + ρ) % g ≠ a := by
  by_cases h : a + ρ < g
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- **`ge:endpoint-splice`, `d = 1`: the words of `J` vanish on `(0, v)`.**  Every returned
position of the restriction chart in `(0, v)` is carried by `+r` to a nonreturned one. -/
theorem words_zero_of_coprime (L : LandingData) (hy : EndpointHyp L) {κ : Chart}
    (k1 : κ.IsProperLegal) (k2 : κ.IsChartOf L.μ.E) (kf : EndpointFrame κ) (k4 : κ.period ∣ L.δ)
    (k5 : ¬ κ.period ∣ L.μ.period)
    (hP : ZeroFilledPeriodic κ (L.μ.period.toNat % κ.ω.period.toNat))
    (hd1 : Nat.gcd κ.ω.period.toNat L.μ.period.toNat = 1) :
    ∀ x : ℕ, 1 ≤ x → x < L.μ.width → wordA L.μ.E x = 0 ∧ wordB L.μ.E x = 0 := by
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
  have hD : IsConnectedSkew κ.D := k1.1
  obtain ⟨u, hu⟩ := k2
  have hPc : IsConnectedSkew κ.parent := k1.2.2.2.isConnectedSkew_compose hD
  have hspP : span κ.parent = r + v := by
    have : (span κ.parent : ℤ) = (r : ℤ) + v := by rw [← hspan, hu, span_translate]
    exact_mod_cast this
  have hspC : span (κ.ω.compose κ.D) = r + v := hspP
  have trA : ∀ y : ℕ, 1 ≤ y → y < r + v → wordA L.μ.E y = wordA (κ.ω.compose κ.D) y :=
    fun y h1 h2 => by
      rw [hu]; exact wordA_translate hPc u (by exact_mod_cast h1) (by rw [hspP]; exact_mod_cast h2)
  have trB : ∀ y : ℕ, 1 ≤ y → y < r + v → wordB L.μ.E y = wordB (κ.ω.compose κ.D) y :=
    fun y h1 h2 => by
      rw [hu]; exact wordB_translate hPc u (by exact_mod_cast h1) (by rw [hspP]; exact_mod_cast h2)
  have cA : ∀ x : ℕ, 1 ≤ x → x < v → wordA L.μ.E ((x + r : ℕ) : ℤ) = wordA L.μ.E (x : ℤ) := by
    intro x h1 h2
    have := hw.copyA x h1 h2
    simp only [show x ≠ 0 by omega, ite_false, sub_zero] at this
    rw [add_comm]; exact this
  have cB : ∀ x : ℕ, 1 ≤ x → x < v → wordB L.μ.E ((x + r : ℕ) : ℤ) = wordB L.μ.E (x : ℤ) := by
    intro x h1 h2
    have := hw.copyB x h1 h2
    simp only [show x ≠ v by omega, ite_false, add_zero] at this
    rw [add_comm]; exact this
  -- `ρ = r mod g` is a nonzero residue, coprime to `g`
  have hρ0 : 0 < r % g := by
    rcases Nat.eq_zero_or_pos (r % g) with h | h
    · exfalso; apply k5
      have : g ∣ r := Nat.dvd_of_mod_eq_zero h
      change κ.ω.period ∣ L.μ.period
      rw [← hgc, ← hrc]; exact_mod_cast this
    · exact h
  have hρg : r % g < g := Nat.mod_lt _ hg0
  have hcop : Nat.gcd (r % g) g = 1 := by rw [← Nat.gcd_rec, hd1]
  have hshift : ∀ x : ℕ, (x + r) % g = (x % g + r % g) % g := fun x => Nat.add_mod x r g
  -- a word vanishing at every residue except `e`, with `e` carried off itself by `+r`
  have core : ∀ (W : ℕ → ℤ) (e : ℕ), e < g →
      (∀ y, 1 ≤ y → y < r + v → y % g ≠ e → W y = 0) →
      (∀ x, 1 ≤ x → x < v → W (x + r) = W x) → ∀ x, 1 ≤ x → x < v → W x = 0 := by
    intro W e he hread hcopy x h1 h2
    by_cases hx : x % g = e
    · rw [← hcopy x h1 h2]
      refine hread (x + r) (by omega) (by omega) ?_
      rw [hshift, hx]; exact add_mod_ne_self he hρ0 hρg
    · exact hread x h1 (by omega) hx
  rcases kf with ⟨hca, hW, hph'⟩ | hW
  · have hκl : κ.ω.IsLegalNonempty := ⟨k1.2.2.2, hW⟩
    have hwzκ : κ.ω.widthZ = (κ.ω.width : ℤ) := rfl
    have hag : κ.ω.width < g := by have := hκl.width_lt_period; omega
    have hper := hP.1 hW
    have zr := zero_of_shift_coprime (f := fun z => zeroFilledRow κ.ω.E g κ.ω.width z) hg0 hag
      (fun z hz => (hper z hz).1) hcop (by unfold zeroFilledRow; simp)
    have zc := zero_of_shift_coprime (f := fun z => zeroFilledCol κ.ω.E g z) hg0 hg0
      (fun z hz => (hper z hz).2) hcop (by unfold zeroFilledCol; simp)
    intro x h1 h2
    refine ⟨core (fun k => wordA L.μ.E k) 0 hg0 (fun y y1 y2 y3 => ?_) cA x h1 h2,
      core (fun k => wordB L.μ.E k) κ.ω.width hag (fun y y1 y2 y3 => ?_) cB x h1 h2⟩
    · rw [trA y y1 y2, readA_ord hκl hD hca hph' (by rw [hspC]; exact y2) y3]
      exact zc _ (Nat.mod_lt _ hg0)
    · rw [trB y y1 y2, readB_ord hκl hD hca hph' y1 (by rw [hspC]; exact y2) y3]
      exact zr _ (Nat.mod_lt _ hg0)
  · have hκl : κ.ω.IsLegalEmpty := ⟨k1.2.2.2, hW⟩
    have hper := hP.2 hW
    have zA := zero_of_shift_coprime (f := fun z => completedA κ.ω.E 0 z) hg0 hg0
      (fun z hz => (hper z hz).1) hcop rfl
    have zB := zero_of_shift_coprime (f := fun z => completedB κ.ω.E 0 z) hg0 hg0
      (fun z hz => (hper z hz).2) hcop rfl
    intro x h1 h2
    refine ⟨core (fun k => wordA L.μ.E k) 0 hg0 (fun y y1 y2 y3 => ?_) cA x h1 h2,
      core (fun k => wordB L.μ.E k) 0 hg0 (fun y y1 y2 y3 => ?_) cB x h1 h2⟩
    · rw [trA y y1 y2, (read_empty hκl hD y1 (by rw [hspC]; exact y2) y3).1]
      exact zA _ (Nat.mod_lt _ hg0)
    · rw [trB y y1 y2, (read_empty hκl hD y1 (by rw [hspC]; exact y2) y3).2]
      exact zB _ (Nat.mod_lt _ hg0)

/-- **`ge:endpoint-splice`, the case `d = 1`.**  The original `W` is `Row_v`, and both caps are the
literal `Row_δ`, fixed by the half-turn. -/
theorem endpointGcdOneCaps (L : LandingData) (n : ℕ) : EndpointGcdOneCaps L n := by
  intro hy hph κ k1 k2 k3 kf k4 k5 hP hd1
  have hJ0 := words_zero_of_coprime L hy k1 k2 kf k4 k5 hP hd1
  obtain ⟨⟨hBc, hDc, hBs, hDs, -⟩, -⟩ := hph hy
  obtain ⟨O, -⟩ := hy.upper
  have hWne := hy.nonempty
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hWne⟩
  have hwv : (L.w : ℤ) < L.μ.width := by exact_mod_cast hy.w_lt
  have hWc : IsConnectedSkew L.μ.W := hl.nonemptyMark.2.1
  have hspan : (span L.μ.W : ℤ) = L.μ.width := rfl
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hp : Pinches L (L.μ.width : ℤ) 0 := pinches_of_original L hWne hy.contacts (by omega) O
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hpl : heightAt L.μ.W (L.w : ℤ) = 1 := hp.2.2.1
  have hpd : heightAt L.μ.W (L.δ - 1) = 1 := hp.2.2.2
  have hlastW : heightAt L.μ.W ((L.μ.width : ℤ) - 1) = 1 := by
    have := heightAt_last hWc; rwa [hspan] at this
  -- the words of `W` vanish on `(0, v)`
  have hW0 : ∀ j : ℤ, 1 ≤ j → j < L.μ.width →
      SkewGluing.wordA L.μ.W j = 0 ∧ SkewGluing.wordB L.μ.W j = 0 := by
    intro j h1 h2
    obtain ⟨x, rfl⟩ : ∃ x : ℕ, j = x := ⟨j.toNat, by omega⟩
    have := hJ0 x (by omega) (by omega)
    rw [← wordA_E_eq_W hl hy.contacts h1 (by omega), ← wordB_E_eq_W hl hy.contacts h1 (by omega)]
    exact this
  -- the words of both caps vanish on `(0, δ)`
  have hB0 : ∀ x : ℤ, 1 ≤ x → x < L.δ →
      SkewGluing.wordA (capB L) x = 0 ∧ SkewGluing.wordB (capB L) x = 0 := by
    intro x h1 h2
    by_cases h0 : L.w = 0
    · have : capB L = L.μ.W := by simp [capB, h0]
      rw [this]; exact hW0 x h1 (by omega)
    · have hb : capB L = contentWindow L.μ.W 0 (L.δ - 1) := by simp [capB, h0]
      rw [hb, wordA_contentWindow hWc (lo := 0) (hi := L.δ - 1) le_rfl (by omega) (by omega)
        (heightAt_zero hWc) hpd (k := x) h1 (by omega),
        wordB_contentWindow hWc (lo := 0) (hi := L.δ - 1) le_rfl (by omega) (by omega)
        (heightAt_zero hWc) hpd (k := x) h1 (by omega), zero_add]
      exact hW0 x h1 (by omega)
  have hD0 : ∀ x : ℤ, 1 ≤ x → x < L.δ →
      SkewGluing.wordA (capD L) x = 0 ∧ SkewGluing.wordB (capD L) x = 0 := by
    intro x h1 h2
    by_cases h0 : L.w = 0
    · have : capD L = L.μ.W := by simp [capD, h0]
      rw [this]; exact hW0 x h1 (by omega)
    · have hd : capD L = contentWindow L.μ.W (L.w : ℤ) ((L.μ.width : ℤ) - 1) := by simp [capD, h0]
      rw [hd, wordA_contentWindow hWc (lo := (L.w : ℤ)) (hi := (L.μ.width : ℤ) - 1) (by omega)
        (by omega) (by omega) hpl hlastW (k := x) h1 (by omega),
        wordB_contentWindow hWc (lo := (L.w : ℤ)) (hi := (L.μ.width : ℤ) - 1) (by omega)
        (by omega) (by omega) hpl hlastW (k := x) h1 (by omega)]
      exact hW0 _ (by omega) (by omega)
  -- `D` is a translate of `B`
  obtain ⟨t, ht⟩ := eq_translate_of_bits hBc hDc (by exact_mod_cast hBs.trans hDs.symm)
    (fun k h1 h2 => by
      change SkewGluing.wordA (capB L) k = SkewGluing.wordA (capD L) k
      rw [(hB0 k (by exact_mod_cast h1) (by rw [← hBs]; exact_mod_cast h2)).1,
        (hD0 k (by exact_mod_cast h1) (by rw [← hBs]; exact_mod_cast h2)).1])
    (fun k h1 h2 => by
      change SkewGluing.wordB (capB L) k = SkewGluing.wordB (capD L) k
      rw [(hB0 k (by exact_mod_cast h1) (by rw [← hBs]; exact_mod_cast h2)).2,
        (hD0 k (by exact_mod_cast h1) (by rw [← hBs]; exact_mod_cast h2)).2])
  have hprof : cellProfile (capB L) = cellProfile (capD L) := by
    rw [ht, cellProfile_translate hBc]
  have key : ∀ X Y : AnyProfile, X = Y →
      X.1 = Y.1 ∧ HEq (betaDiagramOf X.2) (betaDiagramOf Y.2) := by
    rintro X _ rfl; exact ⟨rfl, HEq.rfl⟩
  obtain ⟨k1', k2'⟩ := key _ _ hprof
  refine ⟨k1', k2', rotN_eq_of_cols _ (betaDiagramOf_isNorm _) fun x h0 h1 => ?_⟩
  have hrow : (betaDiagramOf (cellProfile (capD L)).2).row 0 = L.δ := by
    rw [← hDs]; exact xi_zero_cellProfile hDc
  rw [hrow] at h1
  rw [betaWord_profile hDc (by omega) (by rw [hDs]; exact h1)]
  exact (hD0 x (by omega) h1).1

/-- **`ge:endpoint-splice`**, with lower FULL, the case `g ∣ r`, `ge:eq:endpoint-native`, the fold at
`d ≥ 2` and the literal row cap at `d = 1` discharged. -/
theorem endpoint_splice_producer (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) (hJ : SkewRibbonPeriod.JointBelow n)
    (hP : EndpointRestrictionProducer L n) : EndpointSpliceConclusion L :=
  endpoint_splice_native L n hy hph hJ hP (endpointGcdOneCaps L n)

end SkewRibbonRecognition
