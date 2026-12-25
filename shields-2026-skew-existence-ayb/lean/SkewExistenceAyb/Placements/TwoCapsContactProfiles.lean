/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsContactDerivative
import SkewExistenceAyb.Cases.CapRestriction

/-! # Inherited physical profiles for the terminal contact

The cap restriction is used only at positive fitted positions strictly before
its true terminal. No profile is imposed on the closing axis.
-/

namespace SkewExistenceAyb.Placements.TwoCapsContactProfiles

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.Induction.CapRead
open PowerSeries (coeff)

-- TODO-COPIED: skew-existence-ayb/lean/SkewExistenceAyb/Placements/TwoCapsContactDerivative.lean (used quadratic-arm geometry)

/-- The physical cap comparison used by the restriction is the turned
comparison constructed by `cap_input`. -/
theorem capPair_matrix {F G P Zs : Diagram} {N t c : ℕ}
    (E : Layers.CapData F G P Zs N t c) :
    (capPair E).xM = (Layers.cap_input E).1.turn.xM := by
  unfold Coequal.xM
  congr 1
  have sz : span Zs = t+c := E.capFs.span_P
  have sz' : span (rotate Zs) = t+c := by rw [span_rotate, sz]
  have sz'' : span (rotate (rotate Zs)) = t+c := by rw [span_rotate, sz']
  rw [cM_rotate (isConnectedSkew_rotate E.right) sz' sz'',
    cM_rotate E.right sz sz', Matrix.transpose_transpose]

/-- The immediate cap reach is inherited from the actual seed, without
assigning any additional closing-axis profile. -/
theorem inherited_cap_reach {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField}
    (S : CapSetting F G P Zs N t c b d a f) :
    (Layers.cap_input S.cap).1.turn.ReachLE (c-a) := by
  have H := S.cap_reach
  unfold Coequal.ReachLE VanishesBelow at H ⊢
  intro i j hi hj hij
  rw [← capPair_matrix S.cap]
  exact H i j hi hj hij

/-- Both actual lists agree with the seed at a positive fitted cap pair;
the cap's final column is explicitly excluded. -/
theorem inherited_positive_profile {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField}
    (S : CapSetting F G P Zs N t c b d a f) {u i : ℕ}
    (ub : u < b) (ipos : 0 < i) (ibound : i < t+b)
    (iCap : i ≤ t+c) (low : u ≤ c-a+i)
    (proper : i+(c-a) < t+c+u)
    (safe : ¬ (u = b-a ∧ b ∣ i)) :
    ent (Layers.cap_input S.cap).1.turn.xM i (t+c-(i+(c-a)-u)) = f u i ∧
    ent S.cap.pair.turn.xM i (N-(i+(c-a)-u)) = f u i := by
  constructor
  · rw [← capPair_matrix S.cap]
    exact S.cap_lists ub ipos iCap low proper safe
  · have room := S.cap.room
    exact S.lists.lists u ub i ipos ibound low (by omega) safe (by omega)

/-- The inherited proper cap reading on the actual turn has the opposite
profile, still excluding its true terminal and the exceptional grid output. -/
theorem inherited_turned_cap_profile {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField}
    (S : CapSetting F G P Zs N t c b d a f) {u i : ℕ}
    (ub : u < b) (ipos : 0 < i) (ibound : i < t+b)
    (iCap : i ≤ t+c) (low : u ≤ c-a+i)
    (proper : i+(c-a) < t+c+u)
    (safe : ¬ (u = b-a ∧ b ∣ i)) :
    ent (Layers.cap_input S.cap).1.turn.rot.xM i (t+c-(i+(c-a)-u)) = -f u i := by
  rw [(Layers.cap_input S.cap).1.turn.ent_rot]
  exact congrArg Neg.neg ((inherited_positive_profile S ub ipos ibound iCap low proper safe).1)

/-- Read one actual cap arm from the inherited list. The strict output bound
keeps the true terminal out of the profile assignment. -/
theorem inherited_cap_arm {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (capHr : ∀ i j, i+j+(c-a) < t+c → ent (Layers.cap_input S.cap).1.turn.xM i j = 0)
    {u i : ℕ} (ub : u < b) (ipos : 0 < i) (iCap : i ≤ t+c)
    (low : u ≤ c-a+i) (proper : i+(c-a) < t+c+u)
    (safe : ¬ (u = b-a ∧ b ∣ i)) :
    ((Layers.cap_input S.cap).1.turn.board (c-a) capHr).arm u i = f u i := by
  change armF (ent (Layers.cap_input S.cap).1.turn.xM) (t+c) (c-a) u i = f u i
  rw [armF, ite_eq_left (by omega)]
  have index : t+c+u-(c-a)-i = t+c-(i+(c-a)-u) := by omega
  rw [index, ← capPair_matrix S.cap]
  exact S.cap_lists ub ipos iCap low proper safe

/-- On a positive fitted row before the head opening, the cap arm and its
`b`-translate in the actual ambient word have the same measured profile. -/
theorem inherited_shift_arm {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (capHr : ∀ i j, i+j+(c-a) < t+c → ent (Layers.cap_input S.cap).1.turn.xM i j = 0)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    {u i : ℕ} (ub : u < b) (ipos : 0 < i) (before : i < t)
    (low : u ≤ c-a+i) (proper : i+(c-a) < t+c+u)
    (ambientFit : i+b+(c-a) ≤ N+u) (ambientRow : i+b ≤ N)
    (safe : ¬ (u = b-a ∧ b ∣ i)) :
    ((Layers.cap_input S.cap).1.turn.board (c-a) capHr).arm u i =
      (S.cap.pair.turn.board (c-a) ambientHr).arm u (i+b) := by
  have cap := inherited_cap_arm S capHr ub ipos (by omega) low proper safe
  have ambient := TwoCapsTranslatedContact.measured_arm f S.lists ambientHr (i := i+b)
    ub (by omega) (by omega) (by omega) ambientFit (by
      rintro ⟨eq, div⟩
      exact safe ⟨eq, (Nat.dvd_add_left (dvd_refl b)).mp div⟩) ambientRow
  rw [cap, ambient]
  simp only [Nat.cast_add, ZMod.natCast_self, add_zero]

/-- On a positive fitted common row, the inherited cap arm equals the actual
ambient arm, with no grid completion. -/
theorem inherited_common_arm {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (capHr : ∀ i j, i+j+(c-a) < t+c → ent (Layers.cap_input S.cap).1.turn.xM i j = 0)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    {u i : ℕ} (ub : u < b) (ipos : 0 < i) (iCap : i ≤ t+c)
    (window : i < t+b) (low : u ≤ c-a+i)
    (proper : i+(c-a) < t+c+u) (safe : ¬ (u = b-a ∧ b ∣ i)) :
    ((Layers.cap_input S.cap).1.turn.board (c-a) capHr).arm u i =
      (S.cap.pair.turn.board (c-a) ambientHr).arm u i := by
  have cap := inherited_cap_arm S capHr ub ipos iCap low proper safe
  have ambient := TwoCapsTranslatedContact.measured_arm f S.lists ambientHr
    ub ipos window (by omega) (by have := S.cap.room; omega) safe (by have := S.cap.room; omega)
  exact cap.trans ambient.symm

/-- All three actual arm families used by a quadratic term are inherited
from the seed on strictly fitted positive pairs. -/
theorem seed_quadratic_arms {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (capHr : ∀ i j, i+j+(c-a) < t+c → ent (Layers.cap_input S.cap).1.turn.xM i j = 0)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N) {x s T v : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T) (beforeClose : x+T < t+c)
    (landing : x+T+s+v = t+c) (positive : T+v < (c-a)+s)
    (proper : (c-a)+s < b) (lowReach : T ≤ c-a)
    {u : ℕ} (grade : u ≤ (c-a)-T) :
    let B₁ := (Layers.cap_input S.cap).1.turn.board (c-a) capHr
    let B₂ := S.cap.pair.turn.board (c-a) ambientHr
    B₁.arm u (x+s) = B₂.arm u (x+b+s) ∧
    B₁.arm u ((t+c)-((c-a)+s)) = B₂.arm u (N-((c-a)+s)) ∧
    B₁.arm u ((t+c)-(x+T)) = B₂.arm u (N-(x+b+T)) := by
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd bpos S.lists.dvd
  have cd := S.lists.lt
  have room := S.lists.room
  have geom := TwoCapsContactDerivative.used_grade_geometry before inHead landing positive
    S.cb room lowReach grade
  have ub : u < b := by omega
  have safe : ∀ i, ¬ (u = b-a ∧ b ∣ i) := by intro i bad; omega
  have rowpos : 0 < x+s := by omega
  have rJpos : 0 < x+T+u-(c-a) := geom.2.1
  have rJlt : x+T+u-(c-a) < t := geom.2.2.1
  have pairI := inherited_shift_arm S capHr ambientHr (u := u) (i := x+s)
    ub rowpos before (by omega) (by omega) (by omega) (by omega) (safe _)
  have pairQ := inherited_common_arm S capHr ambientHr (u := u) (i := s+u)
    ub geom.1 (by omega) (by omega) (by omega) (by omega) (safe _)
  have pairJ := inherited_shift_arm S capHr ambientHr (u := u) (i := x+T+u-(c-a))
    ub rJpos rJlt (by omega) (by omega) (by omega) (by omega) (safe _)
  have capQ := ((Layers.cap_input S.cap).1.turn.board (c-a) capHr).arm_skew
    (u := u) (i := (t+c)-((c-a)+s)) (j := s+u)
      (by change (t+c-((c-a)+s))+(s+u)+(c-a)=t+c+u; omega)
  have ambQ := (S.cap.pair.turn.board (c-a) ambientHr).arm_skew
    (u := u) (i := N-((c-a)+s)) (j := s+u)
      (by change (N-((c-a)+s))+(s+u)+(c-a)=N+u; omega)
  have capJ := ((Layers.cap_input S.cap).1.turn.board (c-a) capHr).arm_skew
    (u := u) (i := (t+c)-(x+T)) (j := x+T+u-(c-a))
      (by change (t+c-(x+T))+(x+T+u-(c-a))+(c-a)=t+c+u; omega)
  have ambJ := (S.cap.pair.turn.board (c-a) ambientHr).arm_skew
    (u := u) (i := N-(x+b+T)) (j := (x+T+u-(c-a))+b)
      (by change (N-(x+b+T))+(x+T+u-(c-a)+b)+(c-a)=N+u; omega)
  dsimp only
  constructor
  · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using pairI
  constructor
  · rw [capQ, ambQ, pairQ]
  · rw [capJ, ambJ, pairJ]

/-- The two actual quadratic blocks agree using only seed-inherited fitted
grades; neither cap terminal profile nor unmeasured grid value is supplied. -/
theorem seed_quadratic_agree {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (capHr : ∀ i j, i+j+(c-a) < t+c → ent (Layers.cap_input S.cap).1.turn.xM i j = 0)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N) {x s T v : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T) (beforeClose : x+T < t+c)
    (landing : x+T+s+v = t+c) (positive : T+v < (c-a)+s)
    (proper : (c-a)+s < b) :
    let B₁ := (Layers.cap_input S.cap).1.turn.board (c-a) capHr
    let B₂ := S.cap.pair.turn.board (c-a) ambientHr
    quadPart B₁.X (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) =
      quadPart B₂.X (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) := by
  let B₁ := (Layers.cap_input S.cap).1.turn.board (c-a) capHr
  let B₂ := S.cap.pair.turn.board (c-a) ambientHr
  change quadPart B₁.X (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) =
    quadPart B₂.X (x+b+s) (N-(x+b+T)) (N-((c-a)+s))
  have room := S.lists.room
  have short := S.cb
  by_cases high : c-a < T
  · have z₁ : quadPart B₁.X (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) = 0 := by
      apply B₁.quadPart_eq_zero
      change x+s+(t+c-(x+T))+(t+c-((c-a)+s))+2*(c-a) < 2*(t+c)
      omega
    have z₂ : quadPart B₂.X (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) = 0 := by
      apply B₂.quadPart_eq_zero
      change x+b+s+(N-(x+b+T))+(N-((c-a)+s))+2*(c-a) < 2*N
      omega
    exact z₁.trans z₂.symm
  · have low : T ≤ c-a := by omega
    have e₁ := B₁.quadPart_eq_arms (a := x+s) (b := (t+c)-(x+T))
      (k := (t+c)-((c-a)+s)) (m := (c-a)-T)
      (by change x+s+(t+c-(x+T))+(t+c-((c-a)+s))+2*(c-a) =
          2*(t+c)+((c-a)-T); omega)
    have e₂ := B₂.quadPart_eq_arms (a := x+b+s) (b := N-(x+b+T))
      (k := N-((c-a)+s)) (m := (c-a)-T)
      (by change x+b+s+(N-(x+b+T))+(N-((c-a)+s))+2*(c-a) =
          2*N+((c-a)-T); omega)
    rw [e₁, e₂]
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    have hu' : u ≤ (c-a)-T := by have := Finset.mem_range.mp hu; omega
    have hv' : (c-a)-T-u ≤ (c-a)-T := Nat.sub_le _ _
    have H := seed_quadratic_arms S capHr ambientHr ambientRoom before inHead beforeClose landing
      positive proper low hu'
    have H' := seed_quadratic_arms S capHr ambientHr ambientRoom before inHead beforeClose landing
      positive proper low hv'
    dsimp only at H H'
    dsimp only [B₁, B₂]
    rw [H.1, H.2.2, H'.2.1, H'.2.2]

/-- The two actual differentiated entries vanish using the seed's retained
blank, with no assumption about a cap terminal profile or exceptional grid. -/
theorem seed_derivatives_zero {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (capHr : ∀ i j, i+j+(c-a) < t+c → ent (Layers.cap_input S.cap).1.turn.xM i j = 0)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N) {x s T : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T) (beforeClose : x+T < t+c)
    (proper : (c-a)+s < b) :
    ((Layers.cap_input S.cap).1.turn.board (c-a) capHr).deriv
      (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) = 0 ∧
    (S.cap.pair.turn.board (c-a) ambientHr).deriv
      (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) = 0 := by
  have room := S.lists.room
  have z₁ : ent (Layers.cap_input S.cap).1.turn.xM (x+s) ((t+c)-(x+T)) = 0 := by
    by_cases neg : (c-a)+s < T
    · exact capHr _ _ (by omega)
    · have nonnegative : T ≤ (c-a)+s := by omega
      obtain ⟨rowpos, wb, blank⟩ :=
        TwoCapsContactDerivative.terminal_derivative_profile_blank f S.lists S.dvd_t before inHead
          proper nonnegative
      have grade : ((c-a)+s)-T < b := by omega
      have measured := inherited_cap_arm S capHr (i := x+s) (u := ((c-a)+s)-T)
        grade rowpos (by omega) (by omega) (by omega) (by intro bad; omega)
      have val : ((Layers.cap_input S.cap).1.turn.board (c-a) capHr).arm
          (((c-a)+s)-T) (x+s) =
          ent (Layers.cap_input S.cap).1.turn.xM (x+s) ((t+c)-(x+T)) := by
        change armF (ent (Layers.cap_input S.cap).1.turn.xM) (t+c) (c-a)
          (((c-a)+s)-T) (x+s) = _
        rw [armF, ite_eq_left (by omega)]
        congr 1
        omega
      rw [val] at measured
      exact measured.trans blank
  have z₂ : ent S.cap.pair.turn.xM (x+b+s) (N-(x+b+T)) = 0 := by
    by_cases neg : (c-a)+s < T
    · exact ambientHr _ _ (by omega)
    · have nonnegative : T ≤ (c-a)+s := by omega
      obtain ⟨rowpos, wb, blank⟩ :=
        TwoCapsContactDerivative.terminal_derivative_profile_blank f S.lists S.dvd_t before inHead
          proper nonnegative
      have grade : ((c-a)+s)-T < b := by omega
      have measured := TwoCapsTranslatedContact.measured_arm f S.lists ambientHr
        (i := x+b+s) (v := ((c-a)+s)-T) grade (by omega) (by omega) (by omega)
        (by omega) (by intro bad; omega) (by omega)
      have val : (S.cap.pair.turn.board (c-a) ambientHr).arm
          (((c-a)+s)-T) (x+b+s) =
          ent S.cap.pair.turn.xM (x+b+s) (N-(x+b+T)) := by
        change armF (ent S.cap.pair.turn.xM) N (c-a) (((c-a)+s)-T) (x+b+s) = _
        rw [armF, ite_eq_left (by omega)]
        congr 1
        omega
      have shifted : f (((c-a)+s)-T) ((x+b+s : ℕ) : ZMod b) = 0 := by
        simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
        simpa only [Nat.cast_add] using blank
      rw [val] at measured
      exact measured.trans shifted
  exact ⟨Coequal.board_deriv_zero _ _ z₁, Coequal.board_deriv_zero _ _ z₂⟩

/-- At a positive terminal contact, both retained-row multipliers vanish from
the inherited negative blank. No continuation stop or initial kernel witness
is used. -/
theorem seed_retained_blank {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (capHr : ∀ i j, i+j+(c-a) < t+c → ent (Layers.cap_input S.cap).1.turn.xM i j = 0)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N) {x s T v : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T)
    (landing : x+T+s+v = t+c) (positive : T+v < (c-a)+s) :
    ((Layers.cap_input S.cap).1.turn.board (c-a) capHr).arm v (x+s) = 0 ∧
      (S.cap.pair.turn.board (c-a) ambientHr).arm v (x+b+s) = 0 := by
  obtain ⟨rowpos, vb, vex, blank⟩ :=
    TwoCapsFarPositive.positive_profile_blank f S.lists S.dvd_t before inHead landing positive
  have vη := (TwoCapsFarPositive.positive_grade_geometry before inHead landing positive).2.1
  have cap := inherited_cap_arm S capHr (i := x+s) (u := v) vb rowpos
    (by omega) (by omega) (by omega) (by intro bad; exact vex bad.1)
  have amb := TwoCapsTranslatedContact.measured_arm f S.lists ambientHr (i := x+b+s)
    vb (by omega) (by omega) (by omega) (by have := S.lists.room; omega)
    (by intro bad; exact vex bad.1) (by have := S.lists.room; omega)
  have shifted : f v ((x+b+s : ℕ) : ZMod b) = 0 := by
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
    simpa only [Nat.cast_add] using blank
  exact ⟨cap.trans blank, amb.trans shifted⟩

/-- At a positive terminal contact, the two reflected end multipliers vanish
from their own inherited fitted rows, without a stop witness. -/
theorem seed_end_blank {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (capHr : ∀ i j, i+j+(c-a) < t+c → ent (Layers.cap_input S.cap).1.turn.xM i j = 0)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N) {x s T v : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T) (beforeClose : x+T < t+c)
    (landing : x+T+s+v = t+c) (positive : T+v < (c-a)+s) :
    ((Layers.cap_input S.cap).1.turn.board (c-a) capHr).arm v ((t+c)-(x+T)) = 0 ∧
      (S.cap.pair.turn.board (c-a) ambientHr).arm v (N-(x+b+T)) = 0 := by
  obtain ⟨rowpos, rowlt, vb, vex, blank⟩ :=
    TwoCapsContactDerivative.positive_open_profile_blank f S.lists S.dvd_t
      before inHead landing positive
  have room := S.lists.room
  have ac := S.lists.le
  let i := x+T+v-(c-a)
  have iVal : f v (i : ℕ) = 0 := blank
  have cap := inherited_cap_arm S capHr (i := i) (u := v) vb rowpos
    (by omega) (by dsimp [i]; omega) (by dsimp [i]; omega)
    (by intro bad; exact vex bad.1)
  have amb := TwoCapsTranslatedContact.measured_arm f S.lists ambientHr (i := i+b) (v := v)
    vb (by omega) (by omega) (by dsimp [i]; omega) (by dsimp [i]; omega)
    (by intro bad; exact vex bad.1) (by omega)
  have shifted : f v ((i+b : ℕ) : ZMod b) = 0 := by
    simpa only [Nat.cast_add, ZMod.natCast_self, add_zero] using iVal
  have skewCap := ((Layers.cap_input S.cap).1.turn.board (c-a) capHr).arm_skew
    (u := v) (i := (t+c)-(x+T)) (j := i)
    (by change (t+c-(x+T))+i+(c-a)=t+c+v; dsimp [i]; omega)
  have skewAmb := (S.cap.pair.turn.board (c-a) ambientHr).arm_skew
    (u := v) (i := N-(x+b+T)) (j := i+b)
    (by change (N-(x+b+T))+(i+b)+(c-a)=N+v; dsimp [i]; omega)
  rw [skewCap, skewAmb, cap, amb, iVal, shifted, neg_zero]
  exact ⟨rfl, rfl⟩

/-- The remaining shared-direction multiplier is also zero: the reflected
row `s+v` lies in the positive blank of the same measured grade. -/
theorem seed_direction_blank {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (capHr : ∀ i j, i+j+(c-a) < t+c → ent (Layers.cap_input S.cap).1.turn.xM i j = 0)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N) {x s T v : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T)
    (landing : x+T+s+v = t+c) (positive : T+v < (c-a)+s) :
    ((Layers.cap_input S.cap).1.turn.board (c-a) capHr).arm v ((t+c)-((c-a)+s)) = 0 ∧
      (S.cap.pair.turn.board (c-a) ambientHr).arm v (N-((c-a)+s)) = 0 := by
  have geom := TwoCapsFarPositive.positive_grade_geometry before inHead landing positive
  have vη : v < c-a := geom.2.1
  have sBound : s+v ≤ c := geom.2.2.2
  have ac := S.lists.le
  have apos := S.lists.pos
  have short := S.cb
  have room := S.lists.room
  have sgt : a < s := by omega
  have vb : v < b := by omega
  have vex : v ≠ b-a := by omega
  have val0 : f v ((s+v : ℕ) : ZMod b) = 0 := by
    have H := S.lists.lower_blank v vη ((s+v : ℕ) : ℤ) (Or.inr ⟨by omega, by omega⟩)
    simpa only [Int.cast_natCast] using H
  have cap := inherited_cap_arm S capHr (i := s+v) (u := v) vb (by omega)
    (by omega) (by omega) (by omega) (by intro bad; exact vex bad.1)
  have amb := TwoCapsTranslatedContact.measured_arm f S.lists ambientHr (i := s+v)
    vb (by omega) (by omega) (by omega) (by omega)
    (by intro bad; exact vex bad.1) (by omega)
  have skewCap := ((Layers.cap_input S.cap).1.turn.board (c-a) capHr).arm_skew
    (u := v) (i := (t+c)-((c-a)+s)) (j := s+v)
    (by change (t+c-((c-a)+s))+(s+v)+(c-a)=t+c+v; omega)
  have skewAmb := (S.cap.pair.turn.board (c-a) ambientHr).arm_skew
    (u := v) (i := N-((c-a)+s)) (j := s+v)
    (by change (N-((c-a)+s))+(s+v)+(c-a)=N+v; omega)
  rw [skewCap, skewAmb, cap, amb, val0, neg_zero]
  exact ⟨rfl, rfl⟩

/-- The positive contact-grade four-arm terms vanish on both actual boards
without choosing any continuation stop or using a nonzero initial witness.
All three multipliers vanish at their own inherited physical profile rows. -/
theorem seed_contact_grade_zero {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N) {x s T v : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T) (beforeClose : x+T < t+c)
    (landing : x+T+s+v = t+c) (positive : T+v < (c-a)+s) :
    let capHr := TwoCapsContact.board_reach_of_actual (inherited_cap_reach S) (by omega)
    let B₁ := (Layers.cap_input S.cap).1.turn.board (c-a) capHr
    let B₂ := S.cap.pair.turn.board (c-a) ambientHr
    B₁.arms x T ((c-a)+s) (x+s) (x+T) v = 0 ∧
      B₂.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) v = 0 := by
  let capHr := TwoCapsContact.board_reach_of_actual (inherited_cap_reach S) (by omega)
  have retained := seed_retained_blank S capHr ambientHr ambientRoom before inHead landing positive
  have ending := seed_end_blank S capHr ambientHr ambientRoom before inHead beforeClose landing positive
  have direction := seed_direction_blank S capHr ambientHr ambientRoom before inHead landing positive
  dsimp only
  unfold Board.arms
  have r₁ := retained.1
  have r₂ := retained.2
  have e₁ := ending.1
  have e₂ := ending.2
  have d₁ := direction.1
  have d₂ := direction.2
  change ((Layers.cap_input S.cap).1.turn.board (c-a) capHr).arm v
      (((Layers.cap_input S.cap).1.turn.board (c-a) capHr).l-(x+T)) = 0 at e₁
  change (S.cap.pair.turn.board (c-a) ambientHr).arm v
      ((S.cap.pair.turn.board (c-a) ambientHr).l-(x+b+T)) = 0 at e₂
  change ((Layers.cap_input S.cap).1.turn.board (c-a) capHr).arm v
      (((Layers.cap_input S.cap).1.turn.board (c-a) capHr).l-((c-a)+s)) = 0 at d₁
  change (S.cap.pair.turn.board (c-a) ambientHr).arm v
      ((S.cap.pair.turn.board (c-a) ambientHr).l-((c-a)+s)) = 0 at d₂
  simp only [r₁, r₂, e₁, e₂, d₁, d₂, add_zero, zero_mul, sub_self, and_self]

/-- The complete positive terminal-contact ordered comparison follows from
the single actual seed. The ambient equation is on the real global board;
no stopped-continuation witness or cap-terminal profile is introduced. -/
theorem seed_terminal_ordered
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N) {x s T v : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T) (beforeClose : x+T < t+c)
    (landing : x+T+s+v = t+c) (positive : T+v < (c-a)+s)
    (proper : (c-a)+s < b) :
    let capHr := TwoCapsContact.board_reach_of_actual (inherited_cap_reach S) (by omega)
    let B₁ := (Layers.cap_input S.cap).1.turn.board (c-a) capHr
    let B₂ := S.cap.pair.turn.board (c-a) ambientHr
    B₁.deriv (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) = 0 ∧
    B₂.deriv (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) = 0 ∧
    quadPart B₁.X (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) =
      quadPart B₂.X (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) ∧
    (∑ u ∈ Finset.range (N+(c-a)+1), B₁.arms x T ((c-a)+s) (x+s) (x+T) u) =
      (∑ u ∈ Finset.range (N+(c-a)+1), B₂.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) u) ∧
    B₁.arms x T ((c-a)+s) (x+s) (x+T) v = 0 ∧
      B₂.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) v = 0 := by
  let capHr := TwoCapsContact.board_reach_of_actual (inherited_cap_reach S) (by omega)
  let B₁ := (Layers.cap_input S.cap).1.turn.board (c-a) capHr
  let B₂ := S.cap.pair.turn.board (c-a) ambientHr
  have room := S.lists.room
  have short := S.cb
  have zeros := seed_derivatives_zero S capHr ambientHr ambientRoom before inHead beforeClose proper
  have quad := seed_quadratic_agree S capHr ambientHr ambientRoom before inHead beforeClose
    landing positive proper
  have grade := seed_contact_grade_zero S ambientHr ambientRoom before inHead beforeClose landing positive
  have equations := TwoCapsTranslatedContact.paired_ordered_equations B₁ B₂
    (η := c-a) (x₁ := x) (x₂ := x+b) (s := s) (T := T) (U := N+(c-a)+1)
    rfl rfl (by change x+s ≤ t+c; omega) (by change x+b+s ≤ N; omega)
    (by change x+T ≤ t+c; omega) (by change x+b+T ≤ N; omega)
    (by omega) (by change (c-a)+s ≤ t+c; omega) (by change (c-a)+s ≤ N; omega)
    (by change (c-a)+(t+c) < N+(c-a)+1; have := S.cap.room; omega)
    (by change (c-a)+N < N+(c-a)+1; omega)
  have sums :
      (∑ u ∈ Finset.range (N+(c-a)+1), B₁.arms x T ((c-a)+s) (x+s) (x+T) u) =
      ∑ u ∈ Finset.range (N+(c-a)+1), B₂.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) u := by
    have h₁ := equations.1
    have h₂ := equations.2
    change B₁.deriv (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) =
      (∑ u ∈ Finset.range (N+(c-a)+1), B₁.arms x T ((c-a)+s) (x+s) (x+T) u) +
        quadPart B₁.X (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) at h₁
    change B₂.deriv (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) =
      (∑ u ∈ Finset.range (N+(c-a)+1), B₂.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) u) +
        quadPart B₂.X (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) at h₂
    have derivative := zeros.1.trans zeros.2.symm
    linear_combination -h₁ + derivative - quad + h₂
  exact ⟨zeros.1, zeros.2, quad, sums, grade.1, grade.2⟩

/-- The seed-derived comparison on a genuinely fitted stopped continuation.
The stop bound is explicit; no value is asserted at the continuation closing. -/
theorem seed_fitted_terminal_ordered
    {F G P Zs : Diagram} {N t b c d a L : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (head : NaturalHead F N t c b) (stop : TwoCapsContinuationFit.StopAt F N t c b L)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N) {x s T v : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T) (beforeClose : x+T < t+c)
    (landing : x+T+s+v = t+c) (positive : T+v < (c-a)+s)
    (proper : (c-a)+s < b) (atStop : x+b+T < t+L) :
    let capHr := TwoCapsContact.board_reach_of_actual (inherited_cap_reach S) (by omega)
    let B₁ := (Layers.cap_input S.cap).1.turn.board (c-a) capHr
    let B₂ := S.cap.pair.turn.board (c-a) ambientHr
    IsCut F (t+c) ∧ IsCut F (t+(L-1)) ∧ x+b+s < N ∧ x+b+T < N ∧
    B₁.deriv (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) = 0 ∧
    B₂.deriv (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) = 0 ∧
    quadPart B₁.X (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) =
      quadPart B₂.X (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) ∧
    (∑ u ∈ Finset.range (N+(c-a)+1), B₁.arms x T ((c-a)+s) (x+s) (x+T) u) =
      (∑ u ∈ Finset.range (N+(c-a)+1), B₂.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) u) ∧
    B₁.arms x T ((c-a)+s) (x+s) (x+T) v = 0 ∧
      B₂.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) v = 0 := by
  have afterCut : t+c < x+b+s := by omega
  have dirpos : 0 < (c-a)+s := by omega
  have fitted := TwoCapsContinuationFit.fitted_continuation_equation S.cap.pair.turn head stop
    ambientHr before inHead afterCut atStop (Nat.sub_le _ _) dirpos
  obtain ⟨cut₁, cut₂, _, _, _, rowFit, colFit, _, _, _⟩ := fitted
  have ordered := seed_terminal_ordered S ambientHr ambientRoom before inHead beforeClose landing
    positive proper
  exact ⟨cut₁, cut₂, rowFit, colFit, ordered⟩

/-- The real paired weights of the two aligned end readings agree through the
required low range. -/
theorem inherited_low_weights {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField}
    (S : CapSetting F G P Zs N t c b d a f) :
    ∀ k < b, coeff k (wS S.cap.left) = coeff k (wS S.cap.pair.left) := by
  intro k hk
  have bpos : 0 < b := by have := S.lists.pos; have := S.lists.le; have := S.lists.lt; have := S.lists.dvd; omega
  exact S.units k (by omega)

/-- The corresponding inverse paired weights agree on the same real low
range, by inversion of the seed's actual paired-unit agreement. -/
theorem inherited_inverse_low_weights {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField}
    (S : CapSetting F G P Zs N t c b d a f) :
    ∀ k < b, coeff k (wS S.cap.left)⁻¹ = coeff k (wS S.cap.pair.left)⁻¹ := by
  have H := S.units.inv (constantCoeff_wS _) (constantCoeff_wS _)
  intro k hk
  have bpos : 0 < b := by have := S.cb; omega
  exact H k (by omega)

/-- The initial nonzero-witness branch really produces the stop budget; the
no-witness contact grade is handled independently by
`seed_contact_grade_zero`. -/
theorem seed_stop_budget_from_nonzero {F G P Zs : Diagram} {N t b c d a L : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (stop : TwoCapsContinuationFit.StopAt F N t c b L)
    {x s T : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (beforeClose : x+T < t+c) (afterCut : t+c < x+b+s)
    (nonzero : ent (cM S.cap.pair.left S.cap.pair.span_left) (x+b+s-t)
      (N-(b+(x+T-t))) ≠ 0) :
    x+b+T < t+L :=
  TwoCapsFarPositive.stop_budget_from_nonzero S.cap stop S.bt before inHead beforeClose afterCut nonzero

/-- The actual turned ambient list is inherited with the true sign; its
exceptional grid remains omitted. -/
theorem inherited_turned_seed {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField}
    (S : CapSetting F G P Zs N t c b d a f) :
    CapLists S.cap.pair.rot t b c d a (-f) :=
  TwoCapsTurnedGauge.capLists_rot f S.lists

end SkewExistenceAyb.Placements.TwoCapsContactProfiles
