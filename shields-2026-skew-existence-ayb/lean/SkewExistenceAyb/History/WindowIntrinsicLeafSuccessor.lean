/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowIntrinsicLeafAssembly

/-!
# Genuine windows after an intrinsic leaf

The physical cutoff bound fits the next slab; a true parent cut is still
needed at its far endpoint to make a separated weak window.  We construct
that window only from actual cuts, independently on the two headings.
-/

namespace SkewExistenceAyb.History

open SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.Induction SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal

/-- Reflect a real proper parent cut. -/
theorem actual_cut_reflected {F : Diagram} (hF : IsConnectedSkew F) {N k : ℕ}
    (spanF : span F = N) (cut : IsCut F k) : IsCut (rotate F) (N - 1 - k) := by
  have kN : k < N := spanF ▸ cut.1
  have hk : N - 1 - k < span (rotate F) := by rw [span_rotate, spanF]; omega
  refine ⟨hk, ?_⟩
  rw [heightB_rotate hF (spanF.symm ▸ (show N - 1 - k < N by omega)), spanF]
  have back : N - 1 - (N - 1 - k) = k := by omega
  rw [back]
  exact cut.2

/-- The intrinsic slab itself is an actual separated window of the leaf
board, using precisely its own two cuts. -/
theorem intrinsic_leaf_real_slab
    {F E : Diagram} {Q b c : ℕ} (hF : IsConnectedSkew F) (cb : c < b)
    (I : ItemOf F Q (b + c) E) (leaf : IntrinsicCalibratedLeaf hF Q b c I) :
    Slab.Window I.connected I.span_eq c (b - c - 1) := by
  refine ⟨by omega, Slab.sep_of_isCut I.connected I.span_eq leaf.intrinsic_after_c, ?_⟩
  have endEq : c + (b - c - 1) = b - 1 := by omega
  rw [endEq]
  exact Slab.sep_of_isCut I.connected I.span_eq leaf.intrinsic_before_b

/-- The next slab is physically bounded by the paper's `Q+2b-1<N`.
It is a separated window only when its own far cut is known on the parent. -/
theorem actual_leaf_next_slab_window
    {F E : Diagram} {N Q b c : ℕ} (hF : IsConnectedSkew F) (spanF : span F = N)
    (cb : c < b) (I : ItemOf F Q (b + c) E)
    (nextFit : Q + 2 * b - 1 < N) (nextCut : IsCut F (Q + 2 * b - 1)) :
    Slab.Window hF spanF (Q + b + c) (b - c - 1) := by
  have endEq : Q + b + c + (b - c - 1) = Q + 2 * b - 1 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · apply Slab.sep_of_isCut hF spanF
    simpa [Nat.add_assoc] using I.cut_right
  · rw [endEq]
    exact Slab.sep_of_isCut hF spanF nextCut

/-- The actual preceding and following cuts of a leaf give a real opposite
heading window by reflection; the coordinates are computed on the parent
word rather than on a periodic completion. -/
theorem actual_leaf_next_slab_window_turned
    {F E : Diagram} {N Q b c : ℕ} (hF : IsConnectedSkew F) (spanF : span F = N)
    (cb : c < b) (I : ItemOf F Q (b + c) E)
    (nextFit : Q + 2 * b - 1 < N) (nextCut : IsCut F (Q + 2 * b - 1)) :
    let hR := isConnectedSkew_rotate hF
    let spanR : span (rotate F) = N := span_rotate.trans spanF
    Slab.Window hR spanR (N - 1 - (Q + 2 * b - 1)) (b - c - 1) := by
  have close : IsCut F (Q + b + c) := by simpa [Nat.add_assoc] using I.cut_right
  have nearTurn := actual_cut_reflected hF spanF nextCut
  have farTurn := actual_cut_reflected hF spanF close
  have endEq : N - 1 - (Q + 2 * b - 1) + (b - c - 1) = N - 1 - (Q + b + c) := by omega
  refine ⟨by omega, Slab.sep_of_isCut _ _ nearTurn, ?_⟩
  rw [endEq]
  exact Slab.sep_of_isCut _ _ farTurn

/-- The paper's physical successor bound follows from an actual room bound;
it does not by itself assert a separating cut. -/
theorem cutoff_successor_fits {N Q b c : ℕ} (b0 : 0 < b)
    (room : 2 * Q + 3 * b + c ≤ N) : Q + 2 * b - 1 < N := by omega

/-- The existing free-slab comparison derives the needed far cut from a
physical reference on both headings.  The near boundary is already the
leaf's true closing; only the far boundary is required to be free of a
spanning positive leaf.  The stronger fit is exactly the provider's
`cutoff + c < N` hypothesis. -/
theorem leaf_next_cut_of_free_far
    {F G E : Diagram} {N Q b c H t : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N t c b) (turned : NaturalHead (rotate F) N t c b)
    (bt : b ≤ t) (tdvd : b ∣ t) (room : 2 * t + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (I : ItemOf F Q (b + c) E)
    (cb : c < b) (Qdvd : b ∣ Q)
    (fit : Q + 2 * b - 1 + c < N)
    (farFree : ∀ a, a + (b + c) < N → a ≤ Q + 2 * b - 1 →
      Q + 2 * b - 1 < a + (b + c) →
      ¬IsPositiveItem (wordX F) (wordY F) a (a + (b + c))) :
    IsCut F (Q + 2 * b - 1) := by
  have near : IsCut F (Q + b + c) := by simpa [Nat.add_assoc] using I.cut_right
  have phase : ((Q + b + c : ℕ) : ZMod b) = c := by
    have q0 : (Q : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 Qdvd
    simp [Nat.cast_add, q0]
  have endEq : Q + b + c + (b - c - 1) = Q + 2 * b - 1 := by omega
  have fits : Q + b + c + (b - c - 1) + c < N := by omega
  have free : ∀ k, k = Q + b + c ∨ k = Q + b + c + (b - c - 1) →
      ∀ a, a + (b + c) < N → a ≤ k → k < a + (b + c) →
        ¬IsPositiveItem (wordX F) (wordY F) a (a + (b + c)) := by
    intro k side a aN ak ka pos
    rcases side with rfl | e
    · have above := pos.above (Q + b + c) ak ka
      change 1 < heightB F (Q + b + c) at above
      have eq := near.2
      omega
    · rw [endEq] at e
      subst k
      exact farFree a aN ak ka pos
  have cuts := Offsets.natural_free_slab_cuts h S head turned bt tdvd room short OffsetGrowth.base
    phase fits free
  rw [endEq] at cuts
  exact cuts.2

/-- The free-far condition is discharged if the actual successor has its
proper closing cut.  The strict inequality identifies precisely what a
mere ambient stop after the leaf does not supply. -/
theorem leaf_far_free_of_cut
    {F : Diagram} {N Q b c : ℕ}
    (cut : IsCut F (Q + 2 * b - 1)) :
    ∀ a, a + (b + c) < N → a ≤ Q + 2 * b - 1 →
      Q + 2 * b - 1 < a + (b + c) →
      ¬IsPositiveItem (wordX F) (wordY F) a (a + (b + c)) := by
  intro a fit lo hi pos
  have above := pos.above (Q + 2 * b - 1) lo hi
  change 1 < heightB F (Q + 2 * b - 1) at above
  have eq := cut.2
  omega

/-- The measured leading/terminal profiles and genuine same-table periods do
not replace the far cut: given that cut, both actual successor headings fit,
while the intrinsic slab retains its own independent cuts. -/
theorem intrinsic_leaf_three_physical_windows
    {F E : Diagram} {N Q b c R s n v τ a y P q γ L : ℕ}
    {X Y : ℕ → ℕ → HField} {f : ℕ → ZMod s → HField}
    {U T : ZMod q → HField}
    (hF : IsConnectedSkew F) (spanF : span F = N) (cb : c < b)
    (I : ItemOf F Q (b + c) E) (leaf : IntrinsicCalibratedLeaf hF Q b c I)
    (lead : AllTerminalRegularFit X Y n R s v τ a y P q γ f U)
    (current : AllTerminalCurrentFit X Y n R s v τ y L q T)
    (nextFit : Q + 2 * b - 1 < N) (nextCut : IsCut F (Q + 2 * b - 1)) :
    Slab.Window I.connected I.span_eq c (b - c - 1) ∧
    Slab.Window hF spanF (Q + b + c) (b - c - 1) ∧
    (let hR := isConnectedSkew_rotate hF
     let spanR : span (rotate F) = N := span_rotate.trans spanF
     Slab.Window hR spanR (N - 1 - (Q + 2 * b - 1)) (b - c - 1)) ∧
    (∀ i, R - y + 1 ≤ i → i + P ≤ R - 1 →
      table Y n v s τ (R - a) ((i + P : ℕ) : ℤ) = table Y n v s τ (R - a) (i : ℤ)) ∧
    (∀ i, R - y + 1 ≤ i → i + L ≤ R - 1 →
      table Y n v s τ 0 ((i + L : ℕ) : ℤ) = table Y n v s τ 0 (i : ℤ)) := by
  obtain ⟨leadSteps, currentSteps⟩ := same_table_periodic_starts lead current
  exact ⟨intrinsic_leaf_real_slab hF cb I leaf, actual_leaf_next_slab_window hF spanF cb I nextFit nextCut,
    actual_leaf_next_slab_window_turned hF spanF cb I nextFit nextCut, leadSteps, currentSteps⟩

/-- In the physical one-period case, the modulus-width identity and the
paper's successor bound are compatible with the exact leaf closing, while
the far cut remains a separate physical input. -/
theorem one_period_leaf_successor_windows
    (P₀ : Parameters) {F G E : Diagram} (h : Coequal F G P₀.N)
    {Q b K R s v τ y γ L : ℕ} [NeZero b] [NeZero s]
    {X Y : ℕ → ℕ → HField} {f : ℕ → ZMod s → HField}
    {U T : ZMod (Q / s) → HField}
    (lead : AllTerminalRegularFit X Y P₀.n R s v τ (P₀.m / s) y (P₀.p / s) (Q / s) γ f U)
    (current : AllTerminalCurrentFit X Y P₀.n R s v τ y L (Q / s) T)
    (bP : b ∣ P₀.p) (pK : P₀.p ∣ K) (bC : b ≤ P₀.C)
    (width : P₀.C + K = b + P₀.C % b)
    (I : ItemOf F Q (b + P₀.C % b) E)
    (leaf : IntrinsicCalibratedLeaf h.left Q b (P₀.C % b) I)
    (nextFit : Q + 2 * b - 1 < P₀.N)
    (nextCut : IsCut F (Q + 2 * b - 1)) :
    K = 0 ∧ P₀.C = b + P₀.C % b ∧ 2 * b ≤ P₀.p ∧
    Slab.Window I.connected I.span_eq (P₀.C % b) (b - P₀.C % b - 1) ∧
    Slab.Window h.left h.span_left (Q + b + P₀.C % b) (b - P₀.C % b - 1) ∧
    (let hR := isConnectedSkew_rotate h.left
     let spanR : span (rotate F) = P₀.N := span_rotate.trans h.span_left
     Slab.Window hR spanR (P₀.N - 1 - (Q + 2 * b - 1)) (b - P₀.C % b - 1)) := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have cb : P₀.C % b < b := Nat.mod_lt _ b0
  obtain ⟨two, K0, widthC⟩ := one_period_holder_width P₀ b0 bP pK bC width
  obtain ⟨inside, forward, turned, _, _⟩ :=
    intrinsic_leaf_three_physical_windows h.left h.span_left cb I leaf lead current nextFit nextCut
  exact ⟨K0, widthC, two, inside, forward, turned⟩

/-- A real parent cut or, equivalently under the measured free-slab
hypotheses, freedom from a spanning positive leaf supplies the actual
successor on both headings.  No far cut is introduced as a cyclic value. -/
theorem one_period_leaf_successor_of_free_far
    (P₀ : Parameters) {F G E : Diagram} (h : Coequal F G P₀.N)
    {b Q t K R s v τ y γ L : ℕ} [NeZero b] [NeZero s]
    {Fu : ℕ → ZMod b → HField} {X Y : ℕ → ℕ → HField}
    {f : ℕ → ZMod s → HField} {U T : ZMod (Q / s) → HField}
    (lead : AllTerminalRegularFit X Y P₀.n R s v τ (P₀.m / s) y (P₀.p / s) (Q / s) γ f U)
    (current : AllTerminalCurrentFit X Y P₀.n R s v τ y L (Q / s) T)
    (bP : b ∣ P₀.p) (pK : P₀.p ∣ K) (bC : b ≤ P₀.C)
    (width : P₀.C + K = b + P₀.C % b)
    (S : ShorterLists h P₀.H b (P₀.C % b) b Fu)
    (head : NaturalHead F P₀.N t (P₀.C % b) b)
    (turned : NaturalHead (rotate F) P₀.N t (P₀.C % b) b)
    (bt : b ≤ t) (tdvd : b ∣ t) (room : 2 * t + 3 * b + P₀.C % b ≤ P₀.N)
    (short : ShortItems F (b + P₀.C % b))
    (I : ItemOf F Q (b + P₀.C % b) E)
    (leaf : IntrinsicCalibratedLeaf h.left Q b (P₀.C % b) I)
    (Qdvd : b ∣ Q) (fit : Q + 2 * b - 1 + P₀.C % b < P₀.N)
    (farFree : ∀ a, a + (b + P₀.C % b) < P₀.N → a ≤ Q + 2 * b - 1 →
      Q + 2 * b - 1 < a + (b + P₀.C % b) →
      ¬IsPositiveItem (wordX F) (wordY F) a (a + (b + P₀.C % b))) :
    ∃ Ustop : ℕ,
      Ustop = Q + 2 * b - 1 ∧ IsCut F Ustop ∧
      Slab.Window I.connected I.span_eq (P₀.C % b) (b - P₀.C % b - 1) ∧
      Slab.Window h.left h.span_left (Q + b + P₀.C % b) (b - P₀.C % b - 1) ∧
      (let hR := isConnectedSkew_rotate h.left
       let spanR : span (rotate F) = P₀.N := span_rotate.trans h.span_left
       Slab.Window hR spanR (P₀.N - 1 - Ustop) (b - P₀.C % b - 1)) := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have cb : P₀.C % b < b := Nat.mod_lt _ b0
  have cut := leaf_next_cut_of_free_far h S head turned bt tdvd room short I cb Qdvd fit farFree
  have nextFit : Q + 2 * b - 1 < P₀.N := by omega
  obtain ⟨_, _, _, inside, forward, opposite⟩ :=
    one_period_leaf_successor_windows P₀ h lead current bP pK bC width I leaf nextFit cut
  exact ⟨_, rfl, cut, inside, forward, opposite⟩

/-- The exact caller-side companion to the leaf end case carries actual
successor-window cuts rather than assuming the old same-parent leaf cuts. -/
structure IntrinsicLeafSuccessorInput (F : Diagram) (hF : IsConnectedSkew F)
    (N Q b c : ℕ) (hN : span F = N) : Prop where
  leaf : HasIntrinsicSingleLeaf F hF b c Q
  next_fits : Q + 2 * b - 1 < N
  next_cut : IsCut F (Q + 2 * b - 1)

/-- The physical successor input entails the companion leaf branch. -/
theorem intrinsic_successor_input_leaf
    {F : Diagram} {hF : IsConnectedSkew F} {N Q b c : ℕ} {hN : span F = N}
    (input : IntrinsicLeafSuccessorInput F hF N Q b c hN) :
    IntrinsicEndAlternative F hF b c Q (N - Q) :=
  .leaf input.leaf

end SkewExistenceAyb.History
