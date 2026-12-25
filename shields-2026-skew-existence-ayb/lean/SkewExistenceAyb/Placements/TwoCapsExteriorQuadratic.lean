/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsOppositeExterior

/-! # The opposite-exterior quadratic block

The paired skew quadratic products are summed in the actual board before any
profile reading. The putative shared zero must be checked against the exterior
geometry rather than filled with a completed axis value.
-/

namespace SkewExistenceAyb.Placements.TwoCapsExteriorQuadratic

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.Induction.CapRead
open PowerSeries (coeff)

/-- In the positive-width opposite exterior, every nonnegative grade has
`s+u>0`: the shared-zero profile is not a physical row of this branch. -/
theorem exterior_no_shared_zero {t c I J s T u : ℕ} {x : ℤ}
    (cpos : 0 < c) (row : (I : ℤ) = x+s) (col : (J : ℤ) = x+T)
    (after : t+c ≤ I) (before : J ≤ t) : 0 < s+u := by omega

/-- Two actual skew-mate arm values cancel only after their quadratic products
are paired. No value is assigned at a completed zero. -/
theorem skew_quadratic_mates (B : Board HField) {u v i j k : ℕ}
    (mate : i+j+B.e = B.l+u) :
    B.arm u i * B.arm v k + B.arm u j * B.arm v k = 0 := by
  rw [B.arm_skew mate]
  ring

/-- The actual quadratic block at the exact after-cut, written only in the
three physically fitted profiles used by its paired skew products. The
exceptional grade is arithmetically impossible in this block. -/
theorem cut_quadratic_profiles
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N)
    {x : ℤ} {J s T : ℕ}
    (dir : (c-a)+s ≤ b) (edge : s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T)
    (before : J ≤ t) (lowReach : T ≤ c-a) :
    let B := S.cap.pair.turn.board (c-a) ambientHr
    let m := (c-a)-T
    quadPart B.X (t+c) (N-J) (N-((c-a)+s)) =
      -∑ u ∈ Finset.range (m+1),
        (f u (t+c : ℕ) * (-f (m-u) (J-(c-a)+(m-u) : ℕ)) +
         f u (t+c : ℕ) * (-f (m-u) (s+(m-u) : ℕ)) +
         (-f u (J-(c-a)+u : ℕ)) * (-f (m-u) (s+(m-u) : ℕ))) := by
  let B := S.cap.pair.turn.board (c-a) ambientHr
  let m := (c-a)-T
  change quadPart B.X (t+c) (N-J) (N-((c-a)+s)) =
    -∑ u ∈ Finset.range (m+1),
      (f u (t+c : ℕ) * (-f (m-u) (J-(c-a)+(m-u) : ℕ)) +
       f u (t+c : ℕ) * (-f (m-u) (s+(m-u) : ℕ)) +
       (-f u (J-(c-a)+u : ℕ)) * (-f (m-u) (s+(m-u) : ℕ)))
  have room := S.lists.room
  have short := S.cb
  have apos := S.lists.pos
  have ac := S.lists.le
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have formula := B.quadPart_eq_arms (a := t+c) (b := N-J)
    (k := N-((c-a)+s)) (m := m)
    (by change (t+c)+(N-J)+(N-((c-a)+s))+2*(c-a) = 2*N+m
        dsimp [m]
        omega)
  rw [formula]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have hu' : u ≤ m := by have := Finset.mem_range.mp hu; omega
  have hm' : m-u ≤ m := Nat.sub_le _ _
  have uBound : u < b-a := by dsimp [m] at hu'; omega
  have vBound : m-u < b-a := by dsimp [m] at hm'; omega
  have uSafe : ∀ i, ¬ (u = b-a ∧ b ∣ i) := by intro i bad; omega
  have vSafe : ∀ i, ¬ (m-u = b-a ∧ b ∣ i) := by intro i bad; omega
  have ub : u < b := by omega
  have vb : m-u < b := by omega
  have P := TwoCapsOppositeExterior.exterior_used_profiles S ambientHr ambientRoom dir edge row col
    (by omega) before ub (uSafe _) (uSafe _) (fun _ => uSafe _)
  have Q := TwoCapsOppositeExterior.exterior_used_profiles S ambientHr ambientRoom dir edge row col
    (by omega) before vb (vSafe _) (vSafe _) (fun _ => vSafe _)
  have qpos : 0 < s+(m-u) := by
    apply exterior_no_shared_zero (t := t) (c := c) (I := t+c) (J := J) (x := x) (T := T)
    · omega
    · exact row
    · exact col
    · omega
    · exact before
  dsimp only at P Q
  rw [P.1, P.2.1, Q.2.1, Q.2.2 qpos]

/-- If the total quadratic grade is negative, the actual cut-row quadratic
block is zero by the board's real reach bound. -/
theorem cut_quadratic_negative
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T)
    (before : J ≤ t) (high : c-a < T) :
    quadPart (S.cap.pair.turn.board (c-a) ambientHr).X
      (t+c) (N-J) (N-((c-a)+s)) = 0 := by
  have room := S.lists.room
  apply (S.cap.pair.turn.board (c-a) ambientHr).quadPart_eq_zero
  change t+c+(N-J)+(N-((c-a)+s))+2*(c-a) < 2*N
  omega

/-- The three outputs used at each actual quadratic grade are all in the
paper's bounded strip and the shared-zero output is strictly positive. -/
theorem cut_quadratic_outputs
    {t b c a J s T u : ℕ} {x : ℤ}
    (apos : 0 < a) (ac : a ≤ c) (short : c < b) (room : 2*b ≤ t)
    (dir : (c-a)+s ≤ b) (edge : s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T)
    (before : J ≤ t) (_lowReach : T ≤ c-a) (grade : u ≤ (c-a)-T) :
    u < b-a ∧ t+c < t+b ∧ J-(c-a)+u < t+b ∧
      0 < s+u ∧ s+u < 2*b ∧ s+u ≤ t := by
  have ub : u < b := by omega
  have geo := TwoCapsOppositeExterior.exterior_geometry (t := t) (b := b) (c := c)
    (η := c-a) (v := u) (I := t+c) (J := J) room dir edge row col (by omega) before ub
  have nz : 0 < s+u := exterior_no_shared_zero (t := t) (c := c)
    (I := t+c) (J := J) (x := x) (T := T) (by omega) row col (by omega) before
  exact ⟨by omega, by omega, geo.2.2.2.1, nz, geo.2.2.2.2.1, by omega⟩

/-- Every row and input of the three quadratic profile readings is a
strictly positive, strictly internal ambient position at this cut branch. -/
theorem cut_quadratic_positive_pairs
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (ambientRoom : 2*t+c ≤ N)
    {x : ℤ} {J s T u : ℕ} (dir : (c-a)+s ≤ b) (edge : s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T)
    (before : J ≤ t) (lowReach : T ≤ c-a) (grade : u ≤ (c-a)-T) :
    0 < t+c ∧ t+c < N ∧
    0 < t+c+(c-a)-u ∧ t+c+(c-a)-u < N ∧
    0 < J-(c-a)+u ∧ J-(c-a)+u < N ∧ 0 < J ∧ J < N ∧
    0 < s+u ∧ s+u < N ∧ 0 < (c-a)+s ∧ (c-a)+s < N := by
  have apos := S.lists.pos
  have ac := S.lists.le
  have short := S.cb
  have room := S.lists.room
  have outputs := cut_quadratic_outputs apos ac short room dir edge row col before lowReach grade
  have ub : u < b := by omega
  have geo := TwoCapsOppositeExterior.exterior_geometry (t := t) (b := b) (c := c)
    (η := c-a) (v := u) (I := t+c) (J := J) room dir edge row col (by omega) before ub
  omega

/-- The older operator is tested only at the three output rows used by the
paired quadratic grade; a term is removed only under its own negative-grade
inequality, never by a blanket support assumption. -/
theorem cut_quadratic_older_outputs
    {t b c a J s T u k : ℕ} {x : ℤ} (Old : Board HField)
    (oldReach : Old.e = c-a)
    (apos : 0 < a) (ac : a ≤ c) (short : c < b) (room : 2*b ≤ t)
    (dir : (c-a)+s ≤ b) (edge : s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T)
    (before : J ≤ t) (lowReach : T ≤ c-a) (grade : u ≤ (c-a)-T) :
    u < b-a ∧ J-(c-a)+u < t+b ∧ 0 < s+u ∧ s+u ≤ t ∧
    (t+c+(c-a) < k → Old.arm k (t+c) = 0) ∧
    (J-(c-a)+u+(c-a) < k → Old.arm k (J-(c-a)+u) = 0) ∧
    (s+u+(c-a) < k → Old.arm k (s+u) = 0) := by
  have outputs := cut_quadratic_outputs apos ac short room dir edge row col before lowReach grade
  have zeros := TwoCapsOppositeExterior.older_negative_shifted_outputs Old
    (I := t+c) (J := J) (s := s) (v := u) (u := k) oldReach
  exact ⟨outputs.1, outputs.2.2.1, outputs.2.2.2.1, outputs.2.2.2.2.2,
    zeros.1, zeros.2.1, zeros.2.2⟩

/-- On two physically measured coequal seeds, the actual quadratic blocks at
the same cut placement agree. Each measured value comes from its own board;
no equality of terminal columns or whole words is assumed. -/
theorem two_seed_cut_quadratics
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P₁ Z₁ N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ P₂ Z₂ N₂ t c b d a f)
    (r₁ : ∀ i j, i+j+(c-a) < N₁ → ent S₁.cap.pair.turn.xM i j = 0)
    (r₂ : ∀ i j, i+j+(c-a) < N₂ → ent S₂.cap.pair.turn.xM i j = 0)
    (room₁ : 2*t+c ≤ N₁) (room₂ : 2*t+c ≤ N₂)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b) (edge : s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J ≤ t) :
    quadPart (S₁.cap.pair.turn.board (c-a) r₁).X
      (t+c) (N₁-J) (N₁-((c-a)+s)) =
    quadPart (S₂.cap.pair.turn.board (c-a) r₂).X
      (t+c) (N₂-J) (N₂-((c-a)+s)) := by
  by_cases low : T ≤ c-a
  · have H₁ := cut_quadratic_profiles S₁ r₁ room₁ dir edge row col before low
    have H₂ := cut_quadratic_profiles S₂ r₂ room₂ dir edge row col before low
    exact H₁.trans H₂.symm
  · have high : c-a < T := by omega
    have H₁ := cut_quadratic_negative S₁ r₁ room₁ dir row col before high
    have H₂ := cut_quadratic_negative S₂ r₂ room₂ dir row col before high
    exact H₁.trans H₂.symm

/-- The paired cut-row blocks on two real end seeds, with each actual
before/after cut and each cap-to-parent low unit retained separately. -/
theorem paired_cut_quadratics_with_cuts
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P₁ Z₁ N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ P₂ Z₂ N₂ t c b d a f)
    (H₁ : NaturalHead F₁ N₁ t c b) (H₂ : NaturalHead F₂ N₂ t c b)
    (r₁ : ∀ i j, i+j+(c-a) < N₁ → ent S₁.cap.pair.turn.xM i j = 0)
    (r₂ : ∀ i j, i+j+(c-a) < N₂ → ent S₂.cap.pair.turn.xM i j = 0)
    (room₁ : 2*t+c ≤ N₁) (room₂ : 2*t+c ≤ N₂)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b) (edge : s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J ≤ t) :
    IsCut F₁ (t-1) ∧ IsCut F₁ (t+c) ∧ IsCut F₂ (t-1) ∧ IsCut F₂ (t+c) ∧
    (∀ k < b, coeff k (wS S₁.cap.left) = coeff k (wS S₁.cap.pair.left) ∧
      coeff k (wS S₁.cap.left)⁻¹ = coeff k (wS S₁.cap.pair.left)⁻¹ ∧
      coeff k (wS S₂.cap.left) = coeff k (wS S₂.cap.pair.left) ∧
      coeff k (wS S₂.cap.left)⁻¹ = coeff k (wS S₂.cap.pair.left)⁻¹) ∧
    (∀ u, 0 < s+u) ∧
    quadPart (S₁.cap.pair.turn.board (c-a) r₁).X
      (t+c) (N₁-J) (N₁-((c-a)+s)) =
    quadPart (S₂.cap.pair.turn.board (c-a) r₂).X
      (t+c) (N₂-J) (N₂-((c-a)+s)) := by
  have cut₁ : IsCut F₁ (t-1) := ⟨by rw [S₁.cap.pair.span_left]; have := S₁.cap.room; omega,
    H₁.cut_before⟩
  have cut₁' : IsCut F₁ (t+c) := ⟨by rw [S₁.cap.pair.span_left]; exact S₁.cap.room,
    H₁.cut_after⟩
  have cut₂ : IsCut F₂ (t-1) := ⟨by rw [S₂.cap.pair.span_left]; have := S₂.cap.room; omega,
    H₂.cut_before⟩
  have cut₂' : IsCut F₂ (t+c) := ⟨by rw [S₂.cap.pair.span_left]; exact S₂.cap.room,
    H₂.cut_after⟩
  refine ⟨cut₁, cut₁', cut₂, cut₂', ?_, ?_, ?_⟩
  · intro k hk
    exact ⟨TwoCapsContactProfiles.inherited_low_weights S₁ k hk,
      TwoCapsContactProfiles.inherited_inverse_low_weights S₁ k hk,
      TwoCapsContactProfiles.inherited_low_weights S₂ k hk,
      TwoCapsContactProfiles.inherited_inverse_low_weights S₂ k hk⟩
  · intro u
    exact exterior_no_shared_zero (t := t) (c := c) (I := t+c) (J := J) (T := T)
      (by have := S₁.lists.pos; have := S₁.lists.le; omega) row col (by omega) before
  · exact two_seed_cut_quadratics S₁ S₂ r₁ r₂ room₁ room₂ dir edge row col before

/-- If the two actual cap units agree on the needed low range, each seed's
compensator transports that agreement to the two ambient inverse units. -/
theorem two_seed_inverse_units_of_cap_units
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P₁ Z₁ N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ P₂ Z₂ N₂ t c b d a f)
    (capUnits : ∀ k < b, coeff k (wS S₁.cap.left) = coeff k (wS S₂.cap.left)) :
    ∀ k < b, coeff k (wS S₁.cap.pair.turn.left)⁻¹ =
      coeff k (wS S₂.cap.pair.turn.left)⁻¹ := by
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have same : Agree (b-1) (wS S₁.cap.pair.left) (wS S₂.cap.pair.left) := by
    intro k hk
    have h₁ := TwoCapsContactProfiles.inherited_low_weights S₁ k (by omega)
    have h₂ := TwoCapsContactProfiles.inherited_low_weights S₂ k (by omega)
    exact h₁.symm.trans ((capUnits k (by omega)).trans h₂)
  have H := same.inv (constantCoeff_wS _) (constantCoeff_wS _)
  intro k hk
  exact H k (by omega)

/-- Conditional derivative comparison at the actual cut row. Only the
single fitted measured grade, its letter cutoff, and the two actual ambient
inverse-unit coefficients are required. -/
theorem two_seed_cut_derivatives
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P₁ Z₁ N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ P₂ Z₂ N₂ t c b d a f)
    (r₁ : ∀ i j, i+j+(c-a) < N₁ → ent S₁.cap.pair.turn.xM i j = 0)
    (r₂ : ∀ i j, i+j+(c-a) < N₂ → ent S₂.cap.pair.turn.xM i j = 0)
    (room₁ : 2*t+c ≤ N₁) (room₂ : 2*t+c ≤ N₂)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b)
    (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J ≤ t)
    (lowUnits : ∀ k < b, coeff k (wS S₁.cap.pair.turn.left)⁻¹ =
      coeff k (wS S₂.cap.pair.turn.left)⁻¹)
    (letters : ∀ n, b+(((c-a)+s)-T) ≤ n →
      dh n.toPNat' (f (((c-a)+s)-T) (t+c : ℕ)) = 0) :
    (S₁.cap.pair.turn.board (c-a) r₁).deriv (t+c) (N₁-J) (N₁-((c-a)+s)) =
      (S₂.cap.pair.turn.board (c-a) r₂).deriv (t+c) (N₂-J) (N₂-((c-a)+s)) := by
  have apos := S₁.lists.pos
  have ac := S₁.lists.le
  have room := S₁.lists.room
  have Tq : T < (c-a)+s := by omega
  have wb : ((c-a)+s)-T < b := by
    by_cases full : (c-a)+s = b
    · have := fullDirection full
      omega
    · omega
  have qfit₁ : (c-a)+s ≤ N₁ := by omega
  have qfit₂ : (c-a)+s ≤ N₂ := by omega
  have Lfit₁ : b+(((c-a)+s)-T) ≤ N₁ := by omega
  have Lfit₂ : b+(((c-a)+s)-T) ≤ N₂ := by omega
  have value₁ := TwoCapsOppositeExterior.exact_cut_profile S₁ r₁ room₁ wb
  have value₂ := TwoCapsOppositeExterior.exact_cut_profile S₂ r₂ room₂ wb
  have arm₁ : (S₁.cap.pair.turn.board (c-a) r₁).arm (((c-a)+s)-T) (t+c) =
      ent S₁.cap.pair.turn.xM (t+c) (N₁-J) := by
    change armF (ent S₁.cap.pair.turn.xM) N₁ (c-a) (((c-a)+s)-T) (t+c) = _
    rw [armF, ite_eq_left (by omega)]
    congr 1
    omega
  have arm₂ : (S₂.cap.pair.turn.board (c-a) r₂).arm (((c-a)+s)-T) (t+c) =
      ent S₂.cap.pair.turn.xM (t+c) (N₂-J) := by
    change armF (ent S₂.cap.pair.turn.xM) N₂ (c-a) (((c-a)+s)-T) (t+c) = _
    rw [armF, ite_eq_left (by omega)]
    congr 1
    omega
  rw [arm₁] at value₁
  rw [arm₂] at value₂
  have val := value₁.trans value₂.symm
  have hV : ∀ n, b+(((c-a)+s)-T) ≤ n →
      dh n.toPNat' (ent S₁.cap.pair.turn.xM (t+c) (N₁-J)) = 0 := by
    intro n hn
    rw [value₁]
    exact letters n hn
  exact deriv_eq_deriv S₁.cap.pair.turn S₂.cap.pair.turn r₁ r₂
    (a := t+c) (b := N₁-J) (a' := t+c) (b' := N₂-J)
    (t := (c-a)+s) (L := b+(((c-a)+s)-T))
    qfit₁ qfit₂ Lfit₁ Lfit₂ val hV (fun k hk => lowUnits k (by omega))

/-- The derivative comparison from the actual cap-unit relation rather than
an assumed equality of ambient inverse weights. -/
theorem two_seed_cut_derivatives_from_cap_units
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P₁ Z₁ N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ P₂ Z₂ N₂ t c b d a f)
    (r₁ : ∀ i j, i+j+(c-a) < N₁ → ent S₁.cap.pair.turn.xM i j = 0)
    (r₂ : ∀ i j, i+j+(c-a) < N₂ → ent S₂.cap.pair.turn.xM i j = 0)
    (room₁ : 2*t+c ≤ N₁) (room₂ : 2*t+c ≤ N₂)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b)
    (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J ≤ t)
    (capUnits : ∀ k < b, coeff k (wS S₁.cap.left) = coeff k (wS S₂.cap.left))
    (letters : ∀ n, b+(((c-a)+s)-T) ≤ n →
      dh n.toPNat' (f (((c-a)+s)-T) (t+c : ℕ)) = 0) :
    (S₁.cap.pair.turn.board (c-a) r₁).deriv (t+c) (N₁-J) (N₁-((c-a)+s)) =
      (S₂.cap.pair.turn.board (c-a) r₂).deriv (t+c) (N₂-J) (N₂-((c-a)+s)) :=
  two_seed_cut_derivatives S₁ S₂ r₁ r₂ room₁ room₂ dir fullDirection row col before
    (two_seed_inverse_units_of_cap_units S₁ S₂ capUnits) letters

/-- The two real cut-row ordered equations compare completely once the
single used profile's letter cutoff and the actual cross-board low inverse
units are supplied. Quadratic equality is proved above, not assumed. -/
theorem two_seed_cut_ordered
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P₁ Z₁ N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ P₂ Z₂ N₂ t c b d a f)
    (r₁ : ∀ i j, i+j+(c-a) < N₁ → ent S₁.cap.pair.turn.xM i j = 0)
    (r₂ : ∀ i j, i+j+(c-a) < N₂ → ent S₂.cap.pair.turn.xM i j = 0)
    (room₁ : 2*t+c ≤ N₁) (room₂ : 2*t+c ≤ N₂)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b)
    (edge : s = b → 0 < T) (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J ≤ t)
    (lowUnits : ∀ k < b, coeff k (wS S₁.cap.pair.turn.left)⁻¹ =
      coeff k (wS S₂.cap.pair.turn.left)⁻¹)
    (letters : ∀ n, b+(((c-a)+s)-T) ≤ n →
      dh n.toPNat' (f (((c-a)+s)-T) (t+c : ℕ)) = 0) :
    let B₁ := S₁.cap.pair.turn.board (c-a) r₁
    let B₂ := S₂.cap.pair.turn.board (c-a) r₂
    B₁.deriv (t+c) (N₁-J) (N₁-((c-a)+s)) =
      B₂.deriv (t+c) (N₂-J) (N₂-((c-a)+s)) ∧
    quadPart B₁.X (t+c) (N₁-J) (N₁-((c-a)+s)) =
      quadPart B₂.X (t+c) (N₂-J) (N₂-((c-a)+s)) ∧
    (∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₁.arms x T ((c-a)+s) (t+c) J u) =
      ∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₂.arms x T ((c-a)+s) (t+c) J u := by
  let B₁ := S₁.cap.pair.turn.board (c-a) r₁
  let B₂ := S₂.cap.pair.turn.board (c-a) r₂
  have room := S₁.lists.room
  have apos := S₁.lists.pos
  have ac := S₁.lists.le
  have derivative := two_seed_cut_derivatives S₁ S₂ r₁ r₂ room₁ room₂ dir fullDirection row col
    before lowUnits letters
  have quadratic := two_seed_cut_quadratics S₁ S₂ r₁ r₂ room₁ room₂ dir edge row col before
  have eq₁ := B₁.ordered_arms (x := x) (T := T) (t := (c-a)+s) (I := t+c) (J := J)
    (U := N₁+N₂+(c-a)+1)
    (by change (((t+c : ℕ) : ℤ)) = x+(((c-a)+s : ℕ) : ℤ)-(((c-a) : ℕ) : ℤ)
        push_cast
        omega)
    col (by change t+c ≤ N₁; omega) (by change J ≤ N₁; omega)
    (by omega) (by change (c-a)+s ≤ N₁; omega)
    (by change (c-a)+N₁ < N₁+N₂+(c-a)+1; omega)
  have eq₂ := B₂.ordered_arms (x := x) (T := T) (t := (c-a)+s) (I := t+c) (J := J)
    (U := N₁+N₂+(c-a)+1)
    (by change (((t+c : ℕ) : ℤ)) = x+(((c-a)+s : ℕ) : ℤ)-(((c-a) : ℕ) : ℤ)
        push_cast
        omega)
    col (by change t+c ≤ N₂; omega) (by change J ≤ N₂; omega)
    (by omega) (by change (c-a)+s ≤ N₂; omega)
    (by change (c-a)+N₂ < N₁+N₂+(c-a)+1; omega)
  change B₁.deriv (t+c) (N₁-J) (N₁-((c-a)+s)) =
    (∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₁.arms x T ((c-a)+s) (t+c) J u) +
      quadPart B₁.X (t+c) (N₁-J) (N₁-((c-a)+s)) at eq₁
  change B₂.deriv (t+c) (N₂-J) (N₂-((c-a)+s)) =
    (∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₂.arms x T ((c-a)+s) (t+c) J u) +
      quadPart B₂.X (t+c) (N₂-J) (N₂-((c-a)+s)) at eq₂
  have sums :
      (∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₁.arms x T ((c-a)+s) (t+c) J u) =
      ∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₂.arms x T ((c-a)+s) (t+c) J u := by
    linear_combination -eq₁ + derivative - quadratic + eq₂
  exact ⟨derivative, quadratic, sums⟩

end SkewExistenceAyb.Placements.TwoCapsExteriorQuadratic
