/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CapEdgeTraces
import SkewRestorationBash.Exit.CapEdgeDiagStrain
import SkewRestorationBash.Exit.MateRowZero
import SkewRestorationBash.Exit.AllEastPivots

/-!
# The ceiling of the change from the cap window to the first marked band

At an all-east one-tail entrance, the change from the cap window to the first marked band has no
non-first-row entry at an offset at or above the terminal span `d = w - c`, in either reading.
Offsets above `d` vanish by the stationarity of the mate above the terminal span.  At offset `d`
the strain `x_i = (Z_σ - I_σ)_{i,i+d}` obeys the energy identity of `cap_edge_energy`, and the
pole argument `edge_diag_strain_zero` kills it.

The paper (`subsec:private-suffix-e31`): "Therefore the \(d\)-th diagonal strain
\(x_i=(\Delta Y)_{i,i+d}\) obeys \(\sum_i x_i^2=\chi_T^{-1}\sum_i x_i\).  Its only possible finite
poles are simple connected factors of the actual complete physical positive components; ... At
every other such prime the moving coefficient \(1/\chi_T\) is regular, so the formally real
double-residue sum of squares kills that prime.  The residue at \(\pi\) was already zero.  The
remaining polynomial has homogeneous raw weight \(-d\), hence is zero."

**Conditional on** the premise `hpole`.  For the terminal start `c` there is a reading
`σ₀` such that, at every selected prime of a connected diagram, either the difference `cc` of the two first-row
corner entries of the readings is regular, or every offset-`d` entry of `Z_{σ₀} - I_{σ₀}`, in the
first row too, is regular.  The paper's reasons (`subsec:private-suffix-e30`): at primes other than
the terminal prime \(\pi\) the moving coefficient \(1/\chi_T\) is regular, and at \(\pi\) the
residue of every entry is the negative change of the \(\pi\)-occupancy, which vanishes on the edge.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 800000 in
/-- **The ceiling of the first-band change.** -/
theorem all_east_cap_edge_ceiling {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ)
    (hpole : ∀ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) →
      0 < c.val → c.val < χ.ω.width → ∃ σ₀ : Bool,
      ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP),
      (∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH σ₀) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH (!σ₀)) χ.ω.period.toNat
            (χ.ω.width + 1)) 0 ⟨χ.ω.width - c.val, by omega⟩) ∨
        ∀ i k : Fin (χ.ω.width + 1), k.val = i.val + (χ.ω.width - c.val) →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (oneTailOriginalRead H hH hNH σ₀) χ.ω.period.toNat (χ.ω.width + 1) -
              noTailWindow (oneTailOriginalRead H hH hNH σ₀) 0 (χ.ω.width + 1)) i k) :
    ∀ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) →
      ∀ (σ : Bool) (i j : Fin (χ.ω.width + 1)), 0 < i.val →
        i.val + (χ.ω.width - c.val) ≤ j.val →
        (noTailWindow (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1)) i j = 0 := by
  classical
  intro c hcR
  obtain ⟨c₁, hcR₁, hc0, hcw, hstat⟩ := mate_band_stationary_above hχ hW hHH hI hph hshort hF hNF
    hFTop hH hs hNH hHTop hAE
  obtain ⟨c₃, hcR₃, -, -, hXint, -, -, hnf, -, -, hSrc⟩ :=
    source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcutF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcc₁ : c₁ = c := BlockCorner.ReaderStart.unique (hcR₁ hcutF) (hcR hcutF)
  have hcc₃ : c₃ = c := BlockCorner.ReaderStart.unique (hcR₃ hcutF) (hcR hcutF)
  subst hcc₁ hcc₃
  have hpole' := hpole c₃ hcR hc0 hcw
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let h := oneTailOriginalRead H hH hNH
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  have ha : p + (w + 1) ≤ N + 1 := by omega
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have hGrid : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      OrdinaryRibbonGridCuts D.diagram (span χ.D) p w := by
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have hcuts : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) ∧
        HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    intro D hD
    refine ⟨by simpa using (hGrid D hD).1 1 (by omega) (by omega), ?_, ?_⟩
    · have := (hGrid D hD).2 1 (by omega)
      rwa [show 1 * p + w + 1 = p + (w + 1) by omega] at this
    · have := (hGrid D hD).2 0 (by omega)
      rwa [show 0 * p + w + 1 = w + 1 by omega] at this
  have cut0 : ∀ D : NoTailRead N, HasPhysicalSquareCutBefore D.diagram 0 := fun D i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have band1 : ∀ R : NoTailRead N, oneTailBand R p w 1 = noTailWindow R p (w + 1) := by
    intro R; simp [oneTailBand]
  have band0 : ∀ R : NoTailRead N, oneTailBand R p w 0 = noTailWindow R 0 (w + 1) := by
    intro R; simp [oneTailBand]
  have win : ∀ (R : NoTailRead N) (a : ℕ) (hb : a + (w + 1) ≤ N + 1),
      noTailWindow R a (w + 1) = R.Q.submatrix (strideWindow hb) (strideWindow hb) :=
    fun R a hb => dite_eq_left hb
  have hd0 : 0 < w - c₃.val := by omega
  have hdw : w - c₃.val ≤ w := by omega
  -- upper cuts of the change, both readings
  have UC : ∀ (σ : Bool) (a b : Fin (w + 1)), a.val + (w - c₃.val) < b.val →
      noTailWindow (h σ) p (w + 1) a b = noTailWindow (h σ) 0 (w + 1) a b := by
    intro σ a b hab
    have := hstat 1 (by omega) (by omega) σ a b hab
    rwa [band1, band0] at this
  -- the source
  have hfitp : 1 * p + (w + 1) ≤ N + 1 := by omega
  have hfit00 : 0 * p + (w + 1) ≤ N + 1 := by omega
  have hsrcF : noTailWindow (f false) p (w + 1) = noTailWindow (f false) 0 (w + 1) := by
    have e1 := padWin_eq_band_false hF hNF hFTop hfitp
    have e0 := padWin_eq_band_false hF hNF hFTop hfit00
    have h1 := hXint 1 (by omega) (by omega)
    have h1' : oneTailBand (f false) p w 1 = oneTailBand (f false) p w 0 := by
      rw [← e1, ← e0]; exact h1
    rw [← band1, ← band0]
    exact h1'
  have hsrcT : ∀ a b : Fin (w + 1), a ≠ 0 →
      noTailWindow (f true) p (w + 1) a b = noTailWindow (f true) 0 (w + 1) a b := by
    intro a b hab
    have e1 := padWin_eq_band_true hF hNF hFTop hfitp
    have e0 := padWin_eq_band_true hF hNF hFTop hfit00
    have h1 := hnf a b hab
    have h1' : oneTailBand (f true) p w 0 a b = oneTailBand (f true) p w 1 a b := by
      rw [← e1, ← e0]; exact h1
    rw [← band1, ← band0]
    exact h1'.symm
  have hUCs : ∀ a b : Fin (w + 1), a.val + (w - c₃.val) < b.val →
      noTailWindow (f true) p (w + 1) a b = noTailWindow (f true) 0 (w + 1) a b := by
    intro a b hab
    have h1 := hSrc true 0 1 (by omega) a b hab
    simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul] at h1
    have e1 := padWin_eq_band_true hF hNF hFTop hfitp
    have e0 := padWin_eq_band_true hF hNF hFTop hfit00
    simp only [Nat.one_mul] at e1
    simp only [Nat.zero_mul] at e0
    have h1' : (oneTailBand (f true) p w 1 - oneTailBand (f true) p w 0) a b = 0 := by
      rw [← e1, ← e0]; exact h1
    rw [Matrix.sub_apply, sub_eq_zero] at h1'
    rw [← band1, ← band0]
    exact h1'
  have hZpair : noTailWindow (h false) p (w + 1) + noTailWindow (h true) p (w + 1) =
      noTailWindow (f false) p (w + 1) + noTailWindow (f true) p (w + 1) := by
    rw [win _ p ha, win _ p ha, win _ p ha, win _ p ha]
    exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      X.submatrix (strideWindow ha) (strideWindow ha)) hEq
  have hIpair : noTailWindow (h false) 0 (w + 1) + noTailWindow (h true) 0 (w + 1) =
      noTailWindow (f false) 0 (w + 1) + noTailWindow (f true) 0 (w + 1) := by
    rw [win _ 0 hfit0, win _ 0 hfit0, win _ 0 hfit0, win _ 0 hfit0]
    exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      X.submatrix (strideWindow hfit0) (strideWindow hfit0)) hEq
  have hpair : (noTailWindow (h false) p (w + 1) - noTailWindow (h false) 0 (w + 1)) +
      (noTailWindow (h true) p (w + 1) - noTailWindow (h true) 0 (w + 1)) =
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) +
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) := by
    rw [sub_add_sub_comm, sub_add_sub_comm, hZpair, hIpair]
  have hdI : (⟨w - c₃.val, by omega⟩ : Fin (w + 1)).val = w - c₃.val := rfl
  have hIz : ∀ (σ : Bool) (b : Fin (w + 1)), noTailWindow (h σ) 0 (w + 1) 0 b = 0 := by
    intro σ b
    exact window_zero_first_row (h σ) hfit0 (by simpa using (hcuts _ (by cases σ <;> simp)).2.2) b
  have hIzs : ∀ b : Fin (w + 1), noTailWindow (f true) 0 (w + 1) 0 b = 0 :=
    fun b => window_zero_first_row (f true) hfit0 (by simpa using (hcuts _ (by simp)).2.2) b
  have htr := cap_edge_traces h f hEq hpos hd0 hdw ha hcuts
  dsimp only at htr
  obtain ⟨hE, hS1, hS0⟩ := htr
  have hen := cap_edge_energy (K := CohField) (w := w) (d := w - c₃.val) hdw
    (noTailWindow (h false) p (w + 1)) (noTailWindow (h false) 0 (w + 1))
    (noTailWindow (h true) p (w + 1)) (noTailWindow (h true) 0 (w + 1))
    (noTailWindow (f false) p (w + 1)) (noTailWindow (f false) 0 (w + 1))
    (noTailWindow (f true) p (w + 1)) (noTailWindow (f true) 0 (w + 1))
    (fun i j hij => by rw [Matrix.sub_apply, UC false i j hij, sub_self])
    (fun i j hij => by rw [Matrix.sub_apply, UC true i j hij, sub_self])
    (fun i j hij => by rw [Matrix.sub_apply, hUCs i j hij, sub_self])
    hsrcF (fun i j hij => by rw [Matrix.sub_apply, hsrcT i j hij, sub_self]) hpair
    (hIz false _) (hIz true _) (hIzs _) hE hS1 hS0
  have hoff : ∀ k i : Fin (w + 1), k ≠ 0 →
      (noTailWindow (h false) p (w + 1) - noTailWindow (h false) 0 (w + 1)) k i +
        (noTailWindow (h true) p (w + 1) - noTailWindow (h true) 0 (w + 1)) k i = 0 := by
    intro k i hk
    have h1 := congrFun (congrFun hpair k) i
    simp only [Matrix.add_apply] at h1
    rw [h1, hsrcF, sub_self, Matrix.zero_apply, zero_add, Matrix.sub_apply, hsrcT k i hk, sub_self]
  have hUpper : ∀ σ : Bool, BalancedPrivateUpperCut (w - c₃.val)
      (noTailWindow (h σ) p (w + 1) - noTailWindow (h σ) 0 (w + 1)) := by
    intro σ i j hij
    rw [Matrix.sub_apply, UC σ i j hij, sub_self]
  have hcutσ : ∀ σ : Bool, h σ ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)) := by
    intro σ; cases σ <;> simp
  have ef : ∀ σ : Bool, ∃ q : actualField, positiveRawEmbedding q =
      (noTailWindow (h σ) p (w + 1) - noTailWindow (h σ) 0 (w + 1)) 0 ⟨w - c₃.val, by omega⟩ := by
    intro σ
    obtain ⟨Num, h1, -, -⟩ := window_entry_form (h σ) (B := w - c₃.val) hfit0 ha (cut0 _)
      (by simpa using (hcuts _ (hcutσ σ)).2.2) (hcuts _ (hcutσ σ)).1 (hcuts _ (hcutσ σ)).2.1
      (hUpper σ) 0 ⟨w - c₃.val, by omega⟩ (by simp)
    exact ⟨originalMap Num / originalMap (properJT (h σ)).det, h1.symm⟩
  have step : ∀ σ₀ : Bool,
      (∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP),
      (∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
          ⟨w - c₃.val, by omega⟩) ∨
        ∀ i k : Fin (w + 1), k.val = i.val + (w - c₃.val) →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) i k) →
      (∑ i : Fin (w + 1), ((ordinaryStrideShift CohField (w + 1) (w - c₃.val) *
          (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1))) i i) ^ 2 =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
            ⟨w - c₃.val, by omega⟩ *
          ∑ i : Fin (w + 1), (ordinaryStrideShift CohField (w + 1) (w - c₃.val) *
            (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1))) i i) →
      ∀ i k : Fin (w + 1), i ≠ 0 → k.val = i.val + (w - c₃.val) →
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) i k = 0 := by
    intro σ₀ hσ hid i k hi hik
    obtain ⟨q₀, hq₀⟩ := ef σ₀
    obtain ⟨q₁, hq₁⟩ := ef (!σ₀)
    have hcc : (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
          ⟨w - c₃.val, by omega⟩ =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) 0 ⟨w - c₃.val, by omega⟩ -
          (noTailWindow (h (!σ₀)) p (w + 1) - noTailWindow (h (!σ₀)) 0 (w + 1)) 0
            ⟨w - c₃.val, by omega⟩ := by
      simp only [Matrix.sub_apply, hIz]
      ring
    have hccA : positiveRawEmbedding (q₀ - q₁) =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
          ⟨w - c₃.val, by omega⟩ := by
      rw [map_sub, hq₀, hq₁, hcc]
    exact edge_diag_strain_zero (h σ₀) (B := w - c₃.val) hfit0 ha (cut0 _)
      (by simpa using (hcuts _ (hcutσ σ₀)).2.2) (hcuts _ (hcutσ σ₀)).1 (hcuts _ (hcutσ σ₀)).2.1
      hd0 (by omega) (hUpper σ₀) _ (q₀ - q₁) hccA hid (by
        intro P hP cS
        rcases hσ P hP cS with ⟨z, hz'⟩ | hall
        · left
          refine ⟨z, positiveRawEmbedding.injective ?_⟩
          rw [hz', hccA]
        · right
          exact hall) i k hik
  obtain ⟨σ₀, hσ₀⟩ := hpole'
  have hx₀ : ∀ i k : Fin (w + 1), i ≠ 0 → k.val = i.val + (w - c₃.val) →
      (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) i k = 0 := by
    cases σ₀
    · exact step false hσ₀ hen.1
    · exact step true hσ₀ hen.2
  intro σ i j hi hij
  by_cases hlt : i.val + (w - c₃.val) < j.val
  · rw [Matrix.sub_apply, UC σ i j hlt, sub_self]
  · have hj : j.val = i.val + (w - c₃.val) := by omega
    have hi0 : i ≠ 0 := fun h0 => by subst h0; simp at hi
    cases σ₀ <;> cases σ
    · exact hx₀ i j hi0 hj
    · have := hoff i j hi0
      rw [hx₀ i j hi0 hj, zero_add] at this
      exact this
    · have := hoff i j hi0
      rw [hx₀ i j hi0 hj, add_zero] at this
      exact this
    · exact hx₀ i j hi0 hj

end SkewRestorationBash
