/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.Reduced
import SkewExistenceAyb.Boxes.Centre
import SkewExistenceAyb.OriginalStop.PulseStopAssembly
import SkewExistenceAyb.OriginalStop.OriginalPrimaryStop

/-!
# Actual stages preceding an original positive primary

A node carries the actual normalized pair, leading cycle and stage.  Earlier
failures and their restarts are distinguished from the later positive primary.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset Function SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Induction SkewExistenceAyb.Classification SkewExistenceAyb.Layers

/-- An actual stage, carrying its cycle and its conditional reduced-modulus invariant. -/
structure PrimaryStage {F B : Diagram} {N : ℕ}
    (h : Coequal F B N) (m n Q t D q₀ p l : ℕ) (X Y : ℕ → ℕ → HField) where
  L : ℕ
  positive : 0 < L
  cycle : ZMod L → HField
  normalized : Boxes.Prepared h m Q p X Y
  stage : Boxes.Stage N m n t q₀ l L X Y cycle

/-- The actual initial stage at the original least leading period. -/
noncomputable def initialPrimaryStageStop {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared h m Q p X Y) :
    PrimaryStage h m n Q t D q₀ p l X Y := by
  have : NeZero l := ⟨S.leading.l_pos.ne'⟩
  let data := Boxes.two_box_profile S.entry S.lt S.leading pre.1
  exact ⟨l, S.leading.l_pos, fun z => W z.val, pre,
    ⟨data.1, dvd_rfl, data.2.1, data.2.2.2.2, fun h => (lt_irrefl l h).elim⟩⟩

/-- The initial stage in the general two-box setting. -/
noncomputable def initialPrimaryStage {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.Setting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared h m Q p X Y) :
    PrimaryStage h m n Q t D q₀ p l X Y :=
  initialPrimaryStageStop S.stopSetting pre

/-- Clearing at a prepared stage uses only the stop-setting data. -/
theorem clear_prepared_stop {F B : Diagram} {N m n Q t D q₀ p l L r : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared h m Q p X Y)
    [NeZero L] {C : ZMod L → HField} (St : Boxes.Stage N m n t q₀ l L X Y C)
    (r1 : 1 ≤ r) (rN : r ≤ N - m) (grid : Boxes.Grid N L (m + r) X)
    (off : ∀ u v, u + v = m + r → ¬L ∣ u → ¬L ∣ v → X u v = 0) :
    Boxes.Grid N L (m + r + 1) X := by
  obtain ⟨R, diag, -⟩ := Boxes.reduced_of_changed h S.entry.vX S.entry.vY pre.1
  exact Boxes.clear_grade_stop S (Boxes.basis_of_stop S pre.1 St) (R.localControl r) diag
    (fun w w1 wr np => pre.2 w w1 np (by omega)) r1 rN grid off

/-- An actual first failure at the current stage: the grid holds strictly
before the failure and both physical exponents of its witness are private. -/
structure PrimaryFirstFailure {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {h : Coequal F B N} {X Y : ℕ → ℕ → HField}
    (A : PrimaryStage h m n Q t D q₀ p l X Y) where
  r : ℕ
  u : ℕ
  v : ℕ
  positive : 0 < r
  below_n : r ≤ n - m
  earlier : Boxes.Grid N A.L (m + r) X
  total : u + v = m + r
  u_private : ¬A.L ∣ u
  v_private : ¬A.L ∣ v
  active : X u v ≠ 0

/-- `Boxes.exists_pulse` supplies the genuine first failure and component on the
initial stage, not merely a divisor with compatible arithmetic. -/
theorem initial_actual_failure {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.Setting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared h m Q p X Y)
    (change : ∃ i j, i + j ≤ n ∧ X i j ≠ 0 ∧ ¬(l ∣ i ∧ l ∣ j)) :
    ∃ f : PrimaryFirstFailure (initialPrimaryStage S pre), ∃ q : ℕ,
      Boxes.Pulse h m n D l X f.r q ∧
      ∀ i j, i + j < m + f.r → X i j ≠ 0 → l ∣ i ∧ l ∣ j := by
  obtain ⟨r, q, pulse, earlier⟩ := Boxes.exists_pulse S pre change
  obtain ⟨u, v, total, ou, ov, nz⟩ := pulse.off
  refine ⟨⟨r, u, v, pulse.one_le, pulse.le, ?_, total, ?_, ?_, nz⟩, q, pulse, earlier⟩
  · simpa [initialPrimaryStage, initialPrimaryStageStop] using pulse.grid
  · simpa [initialPrimaryStage, initialPrimaryStageStop] using ou
  · simpa [initialPrimaryStage, initialPrimaryStageStop] using ov

/-- At any actual stage, a failure no later than `n` has a least total and a
real off-both-axes witness there. -/
theorem stage_first_failure {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (A : PrimaryStage h m n Q t D q₀ p l X Y)
    (change : ∃ i j, i + j ≤ n ∧ X i j ≠ 0 ∧ ¬(A.L ∣ i ∧ A.L ∣ j)) :
    Nonempty (PrimaryFirstFailure A) := by
  classical
  have : NeZero A.L := ⟨A.positive.ne'⟩
  have R := (Boxes.reduced_of_changed h S.entry.vX S.entry.vY A.normalized.1).1
  have base := Boxes.grid_one R A.stage.profile
  have ex : ∃ s : ℕ, ∃ i j, i + j = s ∧ X i j ≠ 0 ∧ ¬(A.L ∣ i ∧ A.L ∣ j) := by
    obtain ⟨i, j, fit, ne, bad⟩ := change
    exact ⟨i + j, i, j, rfl, ne, bad⟩
  let s := Nat.find ex
  obtain ⟨i, j, sum, ne, bad⟩ := Nat.find_spec ex
  have sn : s ≤ n := by
    obtain ⟨u, v, fit, nz, off⟩ := change
    exact le_trans (Nat.find_min' ex ⟨u, v, rfl, nz, off⟩) fit
  have ms : m < s := by
    by_contra hms
    exact bad (base i j (by have := S.entry.nN; omega) (by have := S.entry.nN; omega)
      (by omega) ne)
  let r := s - m
  have sr : s = m + r := by dsimp [r]; omega
  have r0 : 0 < r := by dsimp [r]; omega
  have rn : r ≤ n - m := by dsimp [r]; omega
  have prior : Boxes.Grid N A.L (m + r) X := by
    intro u v uN vN before nz
    by_contra off
    apply (Nat.find_min ex (show u + v < s by omega))
    exact ⟨u, v, rfl, nz, off⟩
  have priv : ∃ u v, u + v = m + r ∧ ¬A.L ∣ u ∧ ¬A.L ∣ v ∧ X u v ≠ 0 := by
    by_contra none
    have noPrivate : ∀ u v, u + v = m + r → ¬A.L ∣ u → ¬A.L ∣ v → X u v = 0 := by
      intro u v uv ou ov
      by_contra nz
      exact none ⟨u, v, uv, ou, ov, nz⟩
    have clear := clear_prepared_stop S A.normalized A.stage r0 (by have := S.entry.nN; omega)
      prior noPrivate
    exact bad (clear i j (by have := S.entry.nN; omega) (by have := S.entry.nN; omega)
      (by omega) ne)
  obtain ⟨u, v, uv, ou, ov, nz⟩ := priv
  exact ⟨⟨r, u, v, r0, rn, prior, uv, ou, ov, nz⟩⟩

/-- Two certificates for a stage's first failure have the same actual cost. -/
theorem stage_first_failure_unique {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {h : Coequal F B N} {X Y : ℕ → ℕ → HField}
    {A : PrimaryStage h m n Q t D q₀ p l X Y}
    (mn : m ≤ n) (nN : n ≤ N) (f g : PrimaryFirstFailure A) : f.r = g.r := by
  rcases lt_trichotomy f.r g.r with lt | eq | gt
  · have h := g.earlier f.u f.v (by have := f.below_n; have := f.total; omega)
      (by have := f.below_n; have := f.total; omega) (by have := f.total; omega) f.active
    exact (f.u_private h.1).elim
  · exact eq
  · have h := f.earlier g.u g.v (by have := g.below_n; have := g.total; omega)
      (by have := g.below_n; have := g.total; omega) (by have := g.total; omega) g.active
    exact (g.u_private h.1).elim

/-- The completed component is attached to this actual failure and its least
period; it is not an independently chosen cyclic profile. -/
theorem actual_failure_component {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (A : PrimaryStage h m n Q t D q₀ p l X Y)
    (f : PrimaryFirstFailure A) :
    ∃ q : ℕ, ∃ G : ZMod A.L → HField,
      1 < q ∧ q < A.L ∧ q ∣ A.L ∧ q ∣ n - m ∧ G ≠ 0 ∧
      (∀ z, Periodic G z ↔ (q : ZMod A.L) ∣ z) ∧
      (∀ i : ℕ, 0 < i → i < n → (i : ZMod A.L) ≠ n →
        (i : ZMod A.L) ≠ (n - m - f.r : ℕ) → G i = Boxes.xw X m n i f.r) := by
  have : NeZero A.L := ⟨A.positive.ne'⟩
  obtain ⟨q, q1, qL, qd, qH, _, _, _, G, _, least, _, _, _, val, ne, _⟩ :=
    Boxes.two_box_first_failure_with_least S.pair.not_same S.entry S.lt A.normalized.1 A.stage.profile
      f.positive f.below_n f.earlier f.total f.u_private f.v_private f.active
  exact ⟨q, G, q1, qL, qd, qH, ne, least, val⟩

/-- An old stage is either gridded through `n` or has an actual first failure
strictly before `n` or at the equal-center total. -/
theorem classify_earlier_stage {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (A : PrimaryStage h m n Q t D q₀ p l X Y) :
    Boxes.Grid N A.L (n + 1) X ∨ ∃ f : PrimaryFirstFailure A,
      f.r < n - m ∨ f.r = n - m := by
  classical
  by_cases through : Boxes.Grid N A.L (n + 1) X
  · exact Or.inl through
  · have change : ∃ i j, i + j ≤ n ∧ X i j ≠ 0 ∧ ¬(A.L ∣ i ∧ A.L ∣ j) := by
      by_contra none
      apply through
      intro i j iN jN fit ne
      by_contra bad
      exact none ⟨i, j, by omega, ne, bad⟩
    obtain ⟨f⟩ := stage_first_failure S A change
    exact Or.inr ⟨f, f.below_n.lt_or_eq⟩

/-- A certified strict pre-`n` restart. Its two stages contain the same
normalized arrays; the new cycle is the actual averaged old cycle. -/
structure EarlyRestart {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {h : Coequal F B N} {X Y : ℕ → ℕ → HField}
    (A B' : PrimaryStage h m n Q t D q₀ p l X Y) where
  failure : PrimaryFirstFailure A
  before_n : failure.r < n - m
  q : ℕ
  q_nonunit : 1 < q
  q_lt : q < A.L
  q_dvd : q ∣ A.L
  q_offset : q ∣ n - m
  gap : n - m - failure.r < q
  lag : D < q
  component : ZMod A.L → HField
  component_nonzero : component ≠ 0
  component_least : ∀ z, Periodic component z ↔ (q : ZMod A.L) ∣ z
  component_zero : component 0 = 0
  component_odd : ∀ y, component ((n : ZMod A.L) + (n - m - failure.r : ℕ) - y) =
    -component y
  component_equation : ∀ i j k, i + j + k = (n : ZMod A.L) + (n - m - failure.r : ℕ) →
    component i * (A.cycle j + A.cycle k) + component j * (A.cycle k + A.cycle i) +
      component k * (A.cycle i + A.cycle j) = 0
  component_regular : ∀ i : ℕ, 0 < i → i < n → (i : ZMod A.L) ≠ n →
    (i : ZMod A.L) ≠ (n - m - failure.r : ℕ) →
    component i = Boxes.xw X m n i failure.r
  old_average : ∀ y : ZMod A.L, ¬(q : ZMod A.L) ∣ y →
    ((A.L / q : ℕ) : HField) * A.cycle y =
      ∑ j ∈ range (A.L / q), A.cycle (y - j * q)
  old_exterior_nonzero : ∃ y : ZMod A.L, ¬(q : ZMod A.L) ∣ y ∧ A.cycle y ≠ 0
  new_nonunit : 3 ≤ B'.L
  new_lt : B'.L < q
  new_dvd : B'.L ∣ q
  new_offset : B'.L ∣ n - m - failure.r
  component_off_new : ∀ i : ℕ, ¬B'.L ∣ i → component i = 0
  new_least : ∀ s : ℕ,
    (∀ y, liftSum q A.cycle (y + s) = liftSum q A.cycle y) ↔ B'.L ∣ s
  new_cycle : ∀ z : ZMod B'.L,
    B'.cycle z = liftSum q A.cycle (z.val : ZMod A.L) / ((A.L / q : ℕ) : HField)

/-- Component support and the old grid imply actual support only after the
mixed and exceptional entries have been cleared on the real box. -/
theorem restart_component_clears_failure {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} {A B' : PrimaryStage h m n Q t D q₀ p l X Y}
    (f : PrimaryFirstFailure A) (oldNew : B'.L ∣ A.L)
    (newOffset : B'.L ∣ n - m - f.r) (G : ZMod A.L → HField)
    (offG : ∀ i : ℕ, ¬B'.L ∣ i → G i = 0)
    (regular : ∀ i : ℕ, 0 < i → i < n → (i : ZMod A.L) ≠ n →
      (i : ZMod A.L) ≠ (n - m - f.r : ℕ) → G i = Boxes.xw X m n i f.r) :
    Boxes.Grid N B'.L (m + f.r + 1) X := by
  have mn := S.lt
  have : NeZero B'.L := ⟨B'.positive.ne'⟩
  have prior : Boxes.Grid N B'.L (m + f.r) X := by
    intro i j iN jN fit nz
    obtain ⟨di, dj⟩ := f.earlier i j iN jN fit nz
    exact ⟨oldNew.trans di, oldNew.trans dj⟩
  have noPrivate : ∀ u v, u + v = m + f.r → ¬B'.L ∣ u → ¬B'.L ∣ v → X u v = 0 := by
    intro u v uv ou ov
    have Lu : ¬A.L ∣ u := fun h => ou (oldNew.trans h)
    have Lv : ¬A.L ∣ v := fun h => ov (oldNew.trans h)
    have u0 : 0 < u := Nat.pos_of_ne_zero fun h => ou (h ▸ dvd_zero B'.L)
    have v0 : 0 < v := Nat.pos_of_ne_zero fun h => ov (h ▸ dvd_zero B'.L)
    have un : u < n := by have := f.below_n; omega
    let i := n - u
    have i0 : 0 < i := by dsimp [i]; omega
    have in' : i < n := by dsimp [i]; omega
    have idelta : i = n - m - f.r + v := by
      dsimp [i]
      have := f.below_n
      omega
    have inew : ¬B'.L ∣ i := by
      intro di
      have dv := Nat.dvd_sub di newOffset
      rw [idelta, Nat.add_sub_cancel_left] at dv
      exact ov dv
    have ne1 : (i : ZMod A.L) ≠ n := by
      intro eq
      apply Lu
      have z : (u : ZMod A.L) = 0 := by
        rw [show i = n - u by rfl, Nat.cast_sub un.le] at eq
        linear_combination -eq
      exact (ZMod.natCast_eq_zero_iff u A.L).1 z
    have ne2 : (i : ZMod A.L) ≠ (n - m - f.r : ℕ) := by
      intro eq
      apply Lv
      have z : (v : ZMod A.L) = 0 := by
        rw [idelta, Nat.cast_add] at eq
        linear_combination eq
      exact (ZMod.natCast_eq_zero_iff v A.L).1 z
    have val := regular i i0 in' ne1 ne2
    rw [offG i inew, Boxes.xw, ite_eq_left (by have := f.below_n; omega),
      show n - i = u by dsimp [i]; omega,
      show i + f.r - (n - m) = v by have := f.below_n; omega] at val
    exact val.symm
  exact clear_prepared_stop S B'.normalized B'.stage f.positive
    (by have := S.entry.nN; have := f.below_n; omega) prior noPrivate

/-- An early restart clears its actual failure, including mixed pairs. -/
theorem early_restart_clears_failure {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} {A B' : PrimaryStage h m n Q t D q₀ p l X Y}
    (edge : EarlyRestart A B') : Boxes.Grid N B'.L (m + edge.failure.r + 1) X :=
  restart_component_clears_failure S edge.failure (edge.new_dvd.trans edge.q_dvd)
    edge.new_offset edge.component edge.component_off_new edge.component_regular

/-- Once the real failure is cleared at the new modulus, any next failure is
strictly later. -/
theorem early_restart_later {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} {A B' : PrimaryStage h m n Q t D q₀ p l X Y}
    (edge : EarlyRestart A B') (next : PrimaryFirstFailure B') :
    edge.failure.r < next.r := by
  by_contra late
  have grid := early_restart_clears_failure S edge
  have mn := S.lt
  have hN := S.entry.nN
  have div := grid next.u next.v (by have := next.below_n; have := next.total; omega)
    (by have := next.below_n; have := next.total; omega) (by have := next.total; omega) next.active
  exact next.u_private div.1

/-- A nonzero old exterior makes its actual lift average nonzero. -/
theorem lift_average_nonzero {L q : ℕ} [NeZero L] {C : ZMod L → HField}
    (q0 : 0 < q) (qL : q < L)
    (avg : ∀ y : ZMod L, ¬(q : ZMod L) ∣ y →
      ((L / q : ℕ) : HField) * C y = ∑ j ∈ range (L / q), C (y - j * q))
    (outside : ∃ y : ZMod L, ¬(q : ZMod L) ∣ y ∧ C y ≠ 0) :
    liftSum q C ≠ 0 := by
  intro zero
  obtain ⟨y, hy, Cy⟩ := outside
  have z : ∑ j ∈ range (L / q), C (y - j * q) = 0 := by
    have r : ∑ j ∈ range (L / q), C (y - j * q) =
        liftSum q C (y - ((L / q - 1 : ℕ) : ZMod L) * q) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      congr 1
      rw [Nat.cast_sub (show j ≤ L / q - 1 by omega)]
      ring
    rw [r, zero]
    rfl
  rw [← avg y hy] at z
  refine Cy ((mul_eq_zero.1 z).resolve_left (Nat.cast_ne_zero.2 ?_))
  have := Nat.div_pos qL.le q0
  omega

/-- The earlier first failure whose old exterior is wholly on the component
grid. Its own component, not a replacement list, carries the least period. -/
structure VanishedFirstFailure {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {h : Coequal F B N} {X Y : ℕ → ℕ → HField}
    (A : PrimaryStage h m n Q t D q₀ p l X Y) (f : PrimaryFirstFailure A) where
  q : ℕ
  q_nonunit : 1 < q
  q_lt : q < A.L
  q_dvd : q ∣ A.L
  q_offset : q ∣ n - m
  lag : D < q
  component : ZMod A.L → HField
  component_nonzero : component ≠ 0
  component_least : ∀ z, Periodic component z ↔ (q : ZMod A.L) ∣ z
  component_regular : ∀ i : ℕ, 0 < i → i < n → (i : ZMod A.L) ≠ n →
    (i : ZMod A.L) ≠ (n - m - f.r : ℕ) → component i = Boxes.xw X m n i f.r
  exterior_zero : ∀ y : ZMod A.L, ¬(q : ZMod A.L) ∣ y → A.cycle y = 0

/-- A strict earlier failure either reaches the vanished-average alternative
or produces the actual next averaged stage, with its component and failure. -/
theorem actual_early_restart {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (A : PrimaryStage h m n Q t D q₀ p l X Y)
    (f : PrimaryFirstFailure A) (earlier : f.r < n - m) :
    (D < q₀ ∧ Nonempty (VanishedFirstFailure A f)) ∨
      ∃ B' : PrimaryStage h m n Q t D q₀ p l X Y, Nonempty (EarlyRestart A B') := by
  have : NeZero A.L := ⟨A.positive.ne'⟩
  obtain ⟨q, q1, qL, qd, qH, gap, lag, avg, G, perG, leastG, G0, odd, full, val, Gne, next⟩ :=
    Boxes.two_box_first_failure_with_least S.pair.not_same S.entry S.lt A.normalized.1 A.stage.profile
      f.positive f.below_n f.earlier f.total f.u_private f.v_private f.active
  by_cases van : ∀ y : ZMod A.L, ¬(q : ZMod A.L) ∣ y → A.cycle y = 0
  · exact Or.inl ⟨Boxes.lt_small_stop S A.normalized A.stage qd qH lag van,
      ⟨⟨q, q1, qL, qd, qH, lag, G, Gne, leastG, val, van⟩⟩⟩
  push Not at van
  have av := lift_average_nonzero (by omega : 0 < q) qL avg van
  obtain ⟨P, P3, Pq, Pdq, Pgap, Pper, Poff⟩ := next (by omega) av
  obtain ⟨p0, C', stage, cycle⟩ :=
    Boxes.restart_with_cycle_stop S A.normalized A.stage qL qd qH avg van P3 Pq Pdq Pper
  let B' : PrimaryStage h m n Q t D q₀ p l X Y := ⟨P, by omega, C', A.normalized, stage⟩
  refine Or.inr ⟨B', ⟨?_⟩⟩
  exact ⟨f, earlier, q, q1, qL, qd, qH, gap, lag, G, Gne, leastG, G0, odd, full, val,
    avg, van, P3, Pq, Pdq, Pgap, Poff, Pper, cycle⟩

/-- The initial stage's first component, as returned by `Boxes.exists_pulse`. -/
theorem initial_failure_is_actual {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.Setting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared h m Q p X Y)
    (change : ∃ i j, i + j ≤ n ∧ X i j ≠ 0 ∧ ¬(l ∣ i ∧ l ∣ j)) :
    ∃ f : PrimaryFirstFailure (initialPrimaryStage S pre), ∃ q : ℕ,
      1 < q ∧ q < l ∧ q ∣ l ∧ q ∣ n - m ∧
      ∃ G : ZMod l → HField, G ≠ 0 ∧
        (∀ a, Periodic G a ↔ (q : ZMod l) ∣ a) ∧
        (∀ i : ℕ, 0 < i → i < n → (i : ZMod l) ≠ n →
          (i : ZMod l) ≠ (n - m - f.r : ℕ) → G i = Boxes.xw X m n i f.r) := by
  obtain ⟨f, q, pulse, _⟩ := initial_actual_failure S pre change
  obtain ⟨G, ne, per, _, val⟩ := pulse.component
  exact ⟨f, q, pulse.one_lt, pulse.lt, pulse.dvd, pulse.dvd_offset, G, ne, per, val⟩

/-- A certified equal-center restart. The component and cycle are from the
same first failure; the exterior identity deliberately omits the new grid. -/
structure CenterRestart {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {h : Coequal F B N} {X Y : ℕ → ℕ → HField}
    (A B' : PrimaryStage h m n Q t D q₀ p l X Y) where
  failure : PrimaryFirstFailure A
  at_n : failure.r = n - m
  q : ℕ
  q_nonunit : 1 < q
  q_lt : q < A.L
  q_dvd : q ∣ A.L
  q_offset : q ∣ n - m
  component : ZMod A.L → HField
  component_nonzero : component ≠ 0
  component_least : ∀ z, Periodic component z ↔ (q : ZMod A.L) ∣ z
  component_regular : ∀ i : ℕ, 0 < i → i < n → (i : ZMod A.L) ≠ n →
    (i : ZMod A.L) ≠ (n - m - failure.r : ℕ) →
    component i = Boxes.xw X m n i failure.r
  new_lt : B'.L < A.L
  new_dvd : B'.L ∣ q
  component_off_new : ∀ i : ℕ, ¬B'.L ∣ i → component i = 0
  new_exterior : ∀ j : ℕ, ¬B'.L ∣ j → B'.cycle j = A.cycle j

/-- A genuine equal-center failure either gives the small-lag alternative or
the actual smaller carrier stage and its inherited exterior. -/
theorem actual_center_restart {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (A : PrimaryStage h m n Q t D q₀ p l X Y)
    (f : PrimaryFirstFailure A) (at_n : f.r = n - m) :
    D < q₀ ∨ ∃ B' : PrimaryStage h m n Q t D q₀ p l X Y, Nonempty (CenterRestart A B') := by
  have : NeZero A.L := ⟨A.positive.ne'⟩
  have grid : Boxes.Grid N A.L n X := by
    have sum : m + f.r = n := by rw [at_n, Nat.add_sub_cancel' S.lt.le]
    simpa only [sum] using f.earlier
  have off : ∃ u v, u + v = n ∧ ¬A.L ∣ u ∧ ¬A.L ∣ v ∧ X u v ≠ 0 :=
    ⟨f.u, f.v, by have := f.total; have := S.lt; omega, f.u_private, f.v_private, f.active⟩
  rcases Boxes.centre_with_cycle_stop F B N m n Q t D q₀ p l W h S X Y A.normalized A.L
      A.cycle A.stage grid off with
    small | ⟨q, G, P, p0, C', q1, qL, qd, qH, Gne, least, val, PL, Pq, Goff, stage, exterior⟩
  · exact Or.inl small
  · let B' : PrimaryStage h m n Q t D q₀ p l X Y :=
      ⟨P, Nat.pos_of_ne_zero p0.out, C', A.normalized, stage⟩
    refine Or.inr ⟨B', ⟨?_⟩⟩
    refine ⟨f, at_n, q, q1, qL, qd, qH, G, Gne, least, ?_, PL, Pq, Goff, exterior⟩
    intro i i0 in' neN neδ
    rw [at_n]
    apply val i i0 in' neN
    simpa only [at_n, Nat.sub_self, Nat.cast_zero] using neδ

/-- At an equal-center restart, clearing actual mixed pairs gives the new
grid all the way through `n`. -/
theorem center_restart_clears_failure {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} {A B' : PrimaryStage h m n Q t D q₀ p l X Y}
    (edge : CenterRestart A B') : Boxes.Grid N B'.L (n + 1) X := by
  have cleared := restart_component_clears_failure S edge.failure
    (edge.new_dvd.trans edge.q_dvd)
    (by rw [edge.at_n, Nat.sub_self]; exact dvd_zero _) edge.component
    edge.component_off_new edge.component_regular
  have mn := S.lt
  simpa only [edge.at_n, Nat.add_sub_cancel' mn.le] using cleared

/-- No failure at or before `n` can follow an actually cleared equal-center
restart. -/
theorem center_restart_no_earlier_failure {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} {A B' : PrimaryStage h m n Q t D q₀ p l X Y}
    (edge : CenterRestart A B') : ¬Nonempty (PrimaryFirstFailure B') := by
  rintro ⟨f⟩
  have grid := center_restart_clears_failure S edge
  have mn := S.lt
  have nN := S.entry.nN
  have pair := grid f.u f.v (by have := f.total; have := f.below_n; omega)
    (by have := f.total; have := f.below_n; omega) (by have := f.total; have := f.below_n; omega)
    f.active
  exact f.u_private pair.1

/-- The certified history starts at the real leading cycle. Every edge carries
the actual first failure, old/new cycles, and the same normalized arrays. -/
inductive PrimaryRestartChainStop {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared h m Q p X Y) :
    PrimaryStage h m n Q t D q₀ p l X Y → Prop
  | base : PrimaryRestartChainStop S pre (initialPrimaryStageStop S pre)
  | early {A B'} : PrimaryRestartChainStop S pre A → EarlyRestart A B' → PrimaryRestartChainStop S pre B'
  | centered {A B'} : PrimaryRestartChainStop S pre A → CenterRestart A B' → PrimaryRestartChainStop S pre B'

/-- The same certified chain in the general two-box setting. -/
abbrev PrimaryRestartChain {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.Setting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared h m Q p X Y)
    (A : PrimaryStage h m n Q t D q₀ p l X Y) : Prop :=
  PrimaryRestartChainStop S.stopSetting pre A

/-- Every selected stage retains the conditional reduced-modulus invariant. -/
theorem chain_reduced {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} {S : Boxes.StopSetting h m n Q t D q₀ p l W}
    {X Y : ℕ → ℕ → HField} {pre : Boxes.Prepared h m Q p X Y}
    {A : PrimaryStage h m n Q t D q₀ p l X Y} (_trace : PrimaryRestartChainStop S pre A) :
    A.L < l → A.L ∣ n - m := A.stage.reduced

/-- A first positive primary relative to an old stage. Its witness and all
earlier actual support are carried on the same normalized pair. -/
structure PositivePrimary {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {h : Coequal F B N} {X Y : ℕ → ℕ → HField}
    (A : PrimaryStage h m n Q t D q₀ p l X Y) where
  age : ℕ
  u : ℕ
  v : ℕ
  positive : 0 < age
  in_span : n + age ≤ N
  earlier : Boxes.Grid N A.L (n + age) X
  total : u + v = n + age
  u_private : ¬A.L ∣ u
  v_private : ¬A.L ∣ v
  active : X u v ≠ 0

/-- On a stage gridded through `n`, any later actual grid failure has a first
positive primary, with a genuine off-both-axes witness. -/
theorem select_positive_primary {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (A : PrimaryStage h m n Q t D q₀ p l X Y)
    (through : Boxes.Grid N A.L (n + 1) X)
    (change : ∃ i j, i + j ≤ N ∧ X i j ≠ 0 ∧ ¬(A.L ∣ i ∧ A.L ∣ j)) :
    Nonempty (PositivePrimary A) := by
  classical
  have : NeZero A.L := ⟨A.positive.ne'⟩
  have ex : ∃ a : ℕ, 0 < a ∧ n + a ≤ N ∧
      ∃ i j, i + j = n + a ∧ X i j ≠ 0 ∧ ¬(A.L ∣ i ∧ A.L ∣ j) := by
    obtain ⟨i, j, fit, ne, off⟩ := change
    have after : n < i + j := by
      by_contra hn
      exact off (through i j (by omega) (by omega) (by omega) ne)
    exact ⟨i + j - n, by omega, by omega, i, j, by omega, ne, off⟩
  let a := Nat.find ex
  obtain ⟨a0, aN, i, j, sum, ne, bad⟩ := Nat.find_spec ex
  have before : Boxes.Grid N A.L (n + a) X := by
    intro x y xN yN small nz
    by_contra off
    have after : n < x + y := by
      by_contra hn
      exact off (through x y xN yN (by omega) nz)
    have ax : 0 < x + y - n := by omega
    have : x + y - n < a := by omega
    apply (Nat.find_min ex this)
    exact ⟨ax, by omega, x, y, by omega, nz, off⟩
  have off : ∃ u v, u + v = n + a ∧ ¬A.L ∣ u ∧ ¬A.L ∣ v ∧ X u v ≠ 0 := by
    by_contra none
    have noPrivate : ∀ u v, u + v = m + (n - m + a) → ¬A.L ∣ u → ¬A.L ∣ v → X u v = 0 := by
      intro u v uv ou ov
      by_contra nz
      exact none ⟨u, v, by have := S.lt; omega, ou, ov, nz⟩
    have gr : Boxes.Grid N A.L (m + (n - m + a)) X := by
      rw [show m + (n - m + a) = n + a by have := S.lt; omega]
      exact before
    have clear := clear_prepared_stop S A.normalized A.stage (r := n - m + a)
      (by have := S.lt; omega) (by have := S.lt; omega) gr noPrivate
    exact bad (clear i j (by omega) (by omega) (by have := S.lt; omega) ne)
  obtain ⟨u, v, uv, ou, ov, nz⟩ := off
  exact ⟨⟨a, u, v, a0, aN, before, uv, ou, ov, nz⟩⟩

/-- The positive-excess blank forces the primary cost to lie beyond the
opposite reach, as required by `eq:positive-primary`. -/
theorem positive_primary_width {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (A : PrimaryStage h m n Q t D q₀ p l X Y)
    (P : PositivePrimary A) : N - n < n - m + P.age := by
  have : NeZero A.L := ⟨A.positive.ne'⟩
  have data := S.entry
  have span := P.in_span
  have ageE : P.age ≤ N - n := by omega
  obtain ⟨T, TA, Tw, Tσ, TC, Tx, -⟩ :=
    Boxes.actualStrip_stop S A.normalized A.stage P.positive ageE P.earlier
  have nz := strip_nonzero_of_failure T TA Tw Tσ ageE Tx P.total P.u_private P.v_private P.active
  obtain ⟨k, _, k1, kL, kd, kn, small, _, _, _⟩ := completed_pulse_cycle T TA Tσ nz
  have km : k ∣ m := kd.trans A.stage.profile.dvd_m
  have kH : k ∣ n - m := Nat.dvd_sub kn km
  have H0 : 0 < n - m := by have := S.lt; omega
  have kHle := Nat.le_of_dvd H0 kH
  rw [Tw, Tσ] at small
  omega

/-- A positive primary certifies that no earlier old-grid failure occurred. -/
theorem positive_primary_through_n {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {h : Coequal F B N} {X Y : ℕ → ℕ → HField}
    {A : PrimaryStage h m n Q t D q₀ p l X Y} (P : PositivePrimary A) :
    Boxes.Grid N A.L (n + 1) X := by
  intro i j iN jN fit ne
  exact P.earlier i j iN jN (by have := P.positive; omega) ne

/-- The first positive age is determined by the actual normalized table. -/
theorem positive_primary_unique_age {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {h : Coequal F B N} {X Y : ℕ → ℕ → HField}
    {A : PrimaryStage h m n Q t D q₀ p l X Y} (P Q' : PositivePrimary A) :
    P.age = Q'.age := by
  rcases lt_trichotomy P.age Q'.age with lt | eq | gt
  · have h := Q'.earlier P.u P.v (by have := P.total; have := P.in_span; omega)
      (by have := P.total; have := P.in_span; omega) (by have := P.total; omega) P.active
    exact (P.u_private h.1).elim
  · exact eq
  · have h := P.earlier Q'.u Q'.v (by have := Q'.total; have := Q'.in_span; omega)
      (by have := Q'.total; have := Q'.in_span; omega) (by have := Q'.total; omega) Q'.active
    exact (Q'.u_private h.1).elim

/-- Exact stopping split above `n`: either the old grid reaches the span or
the same stage has a first actual positive primary, with its cost type recorded. -/
theorem classify_positive_stop {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (A : PrimaryStage h m n Q t D q₀ p l X Y)
    (through : Boxes.Grid N A.L (n + 1) X) :
    Boxes.Grid N A.L (N + 1) X ∨ ∃ p : PositivePrimary A,
      N - n < n - m + p.age ∧
      (A.L ∣ n - m + p.age ∨ ¬A.L ∣ n - m + p.age) := by
  classical
  by_cases full : Boxes.Grid N A.L (N + 1) X
  · exact Or.inl full
  · have change : ∃ i j, i + j ≤ N ∧ X i j ≠ 0 ∧ ¬(A.L ∣ i ∧ A.L ∣ j) := by
      by_contra none
      apply full
      intro i j hi hj fit ne
      by_contra bad
      exact none ⟨i, j, by omega, ne, bad⟩
    obtain ⟨p⟩ := select_positive_primary S A through change
    exact Or.inr ⟨p, positive_primary_width S A p, em _⟩

/-- A positive primary at a certified selected stage is an actual entrance
to `lem:original-stop`, on the same arrays and the same selected leading cycle. -/
theorem selected_primary_original_stop_with_dates {F B : Diagram} {n e m Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B (n + e)} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared h m Q p X Y)
    (A : PrimaryStage h m n Q t D q₀ p l X Y) (trace : PrimaryRestartChainStop S pre A)
    (P₀ : PositivePrimary A) :
    ∃ (k : ℕ) (P : ZMod k → HField) (T : Strip HField A.L)
      (X' Y' : ℕ → ℕ → HField),
      PrimaryRestartChainStop S pre A ∧ 1 < k ∧ k < A.L ∧ ∃ kd : k ∣ A.L,
      k ∣ n ∧ e < P₀.age + k ∧ T.A = n ∧ T.w = e ∧ T.σ = P₀.age ∧
      T.C = leadingSlice Y n ∧ T.B = A.cycle ∧
      T.x = (fun s => if -(P₀.age : ℤ) < s ∧ s < n then
        X ((n : ℤ) - s).toNat (s + P₀.age).toNat else 0) ∧
      T.F ≠ 0 ∧ (∀ z : ZMod A.L, T.F z = P (ZMod.castHom kd (ZMod k) z)) ∧
      (∀ z : ZMod A.L, T.F (z + k) = T.F z) ∧
      (∀ t : ℕ, (∀ z : ZMod A.L, T.F (z + t) = T.F z) → k ∣ t) ∧
      (∀ z, P (-(P₀.age : ZMod k) - z) = -P z) ∧
      (∀ z : ZMod k, (∀ x, P (x + z) = P x) → z = 0) ∧
      (∀ s : ℤ, -(e : ℤ) ≤ s → s ≤ -(P₀.age : ℤ) - 1 → P s = 0) ∧
      (∀ s : ℤ, 1 ≤ s → s ≤ (e : ℤ) - P₀.age → P s = 0) ∧
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      (∀ i j, i + j < n + P₀.age → X' i j = X i j) ∧
      (∀ i j, i + j < n + (n - m + P₀.age) → Y' i j = Y i j) ∧
      (∀ i j, i + j ≤ n + e → Y' i j = Y i j) ∧
      (∀ s : ℤ, 0 < s + P₀.age → s < n →
        ¬((A.L : ℤ) ∣ (n : ℤ) - s ∧ (A.L : ℤ) ∣ s + P₀.age) →
          tabZ X' n P₀.age 0 s = P s) ∧
      (A.L ∣ n - m + P₀.age → X' = X ∧ Y' = Y) ∧
      (¬A.L ∣ n - m + P₀.age → ∀ s : ℤ, 0 < s + P₀.age → s < n →
        tabZ X' n P₀.age 0 s = P s) ∧
      (k ≤ e → (∀ i j, Y i j ≠ 0 → i + j ≤ n + e → k ∣ i ∧ k ∣ j) →
        OriginalStopPayloadWithDates n e P₀.age (n - m) Q A.L p k q₀ h X Y X' Y') := by
  have : NeZero A.L := ⟨A.positive.ne'⟩
  have Hm : m + (n - m) = n := Nat.add_sub_cancel' S.lt.le
  have ae : P₀.age ≤ e := by have := P₀.in_span; omega
  have er : e < n - m + P₀.age := by
    have := positive_primary_width S A P₀
    simpa using this
  have failure : ∃ i j, i + j = n + P₀.age ∧ X i j ≠ 0 ∧ (¬A.L ∣ i ∨ ¬A.L ∣ j) :=
    ⟨P₀.u, P₀.v, P₀.total, P₀.active, Or.inl P₀.u_private⟩
  obtain ⟨k, P, T, X', Y', result⟩ :=
    original_primary_stop_with_dates S.pair S.entry S.lt S.leading Hm A.normalized A.stage.profile
      A.stage.dvd A.stage.q₀_dvd A.stage.t_lt A.stage.reduced P₀.positive ae er P₀.earlier failure
  exact ⟨k, P, T, X', Y', trace, result⟩

/-- The narrow selected stop, projecting its same-witness date certificate. -/
theorem selected_primary_original_stop_narrow {F B : Diagram} {n e m Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B (n + e)} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared h m Q p X Y)
    (A : PrimaryStage h m n Q t D q₀ p l X Y) (trace : PrimaryRestartChainStop S pre A)
    (P₀ : PositivePrimary A) :
    ∃ (k : ℕ) (P : ZMod k → HField) (T : Strip HField A.L)
      (X' Y' : ℕ → ℕ → HField),
      PrimaryRestartChainStop S pre A ∧ 1 < k ∧ k < A.L ∧ ∃ kd : k ∣ A.L,
      k ∣ n ∧ e < P₀.age + k ∧ T.A = n ∧ T.w = e ∧ T.σ = P₀.age ∧
      T.C = leadingSlice Y n ∧ T.B = A.cycle ∧
      T.x = (fun s => if -(P₀.age : ℤ) < s ∧ s < n then
        X ((n : ℤ) - s).toNat (s + P₀.age).toNat else 0) ∧
      T.F ≠ 0 ∧ (∀ z : ZMod A.L, T.F z = P (ZMod.castHom kd (ZMod k) z)) ∧
      (∀ z : ZMod A.L, T.F (z + k) = T.F z) ∧
      (∀ t : ℕ, (∀ z : ZMod A.L, T.F (z + t) = T.F z) → k ∣ t) ∧
      (∀ z, P (-(P₀.age : ZMod k) - z) = -P z) ∧
      (∀ z : ZMod k, (∀ x, P (x + z) = P x) → z = 0) ∧
      (∀ s : ℤ, -(e : ℤ) ≤ s → s ≤ -(P₀.age : ℤ) - 1 → P s = 0) ∧
      (∀ s : ℤ, 1 ≤ s → s ≤ (e : ℤ) - P₀.age → P s = 0) ∧
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      (∀ i j, i + j < n + P₀.age → X' i j = X i j) ∧
      (∀ i j, i + j < n + (n - m + P₀.age) → Y' i j = Y i j) ∧
      (∀ i j, i + j ≤ n + e → Y' i j = Y i j) ∧
      (∀ s : ℤ, 0 < s + P₀.age → s < n →
        ¬((A.L : ℤ) ∣ (n : ℤ) - s ∧ (A.L : ℤ) ∣ s + P₀.age) →
          tabZ X' n P₀.age 0 s = P s) ∧
      (A.L ∣ n - m + P₀.age → X' = X ∧ Y' = Y) ∧
      (¬A.L ∣ n - m + P₀.age → ∀ s : ℤ, 0 < s + P₀.age → s < n →
        tabZ X' n P₀.age 0 s = P s) ∧
      (k ≤ e → (∀ i j, Y i j ≠ 0 → i + j ≤ n + e → k ∣ i ∧ k ∣ j) →
        OriginalStopPayload n e P₀.age (n - m) Q A.L p k q₀ h X Y X' Y') := by
  obtain ⟨k, P, T, X', Y', tr, k1, kL, kd, kn, e_lt, TA, Tw, Tσ, TC, TB, Tx, nz,
    readF, perF, leastF, odd, least, negblank, posblank, changed, agreeX, agreeYstrict,
    agreeY, prof, sim, off, stop⟩ := selected_primary_original_stop_with_dates S pre A trace P₀
  refine ⟨k, P, T, X', Y', tr, k1, kL, kd, kn, e_lt, TA, Tw, Tσ, TC, TB, Tx, nz,
    readF, perF, leastF, odd, least, negblank, posblank, changed, agreeX, agreeYstrict,
    agreeY, prof, sim, off, ?_⟩
  exact fun hk hv => (stop hk hv).forget

/-- The selected positive-primary stop in the general two-box setting. -/
theorem selected_primary_original_stop {F B : Diagram} {n e m Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B (n + e)} (S : Boxes.Setting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared h m Q p X Y)
    (A : PrimaryStage h m n Q t D q₀ p l X Y) (trace : PrimaryRestartChain S pre A)
    (P₀ : PositivePrimary A) :
    ∃ (k : ℕ) (P : ZMod k → HField) (T : Strip HField A.L)
      (X' Y' : ℕ → ℕ → HField),
      PrimaryRestartChain S pre A ∧ 1 < k ∧ k < A.L ∧ ∃ kd : k ∣ A.L,
      k ∣ n ∧ e < P₀.age + k ∧ T.A = n ∧ T.w = e ∧ T.σ = P₀.age ∧
      T.C = leadingSlice Y n ∧
      T.x = (fun s => if -(P₀.age : ℤ) < s ∧ s < n then
        X ((n : ℤ) - s).toNat (s + P₀.age).toNat else 0) ∧
      T.F ≠ 0 ∧ (∀ z : ZMod A.L, T.F z = P (ZMod.castHom kd (ZMod k) z)) ∧
      (∀ z : ZMod A.L, T.F (z + k) = T.F z) ∧
      (∀ t : ℕ, (∀ z : ZMod A.L, T.F (z + t) = T.F z) → k ∣ t) ∧
      (∀ z, P (-(P₀.age : ZMod k) - z) = -P z) ∧
      (∀ z : ZMod k, (∀ x, P (x + z) = P x) → z = 0) ∧
      (∀ s : ℤ, -(e : ℤ) ≤ s → s ≤ -(P₀.age : ℤ) - 1 → P s = 0) ∧
      (∀ s : ℤ, 1 ≤ s → s ≤ (e : ℤ) - P₀.age → P s = 0) ∧
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      (∀ i j, i + j < n + P₀.age → X' i j = X i j) ∧
      (∀ i j, i + j < n + (n - m + P₀.age) → Y' i j = Y i j) ∧
      (∀ i j, i + j ≤ n + e → Y' i j = Y i j) ∧
      (∀ s : ℤ, 0 < s + P₀.age → s < n →
        ¬((A.L : ℤ) ∣ (n : ℤ) - s ∧ (A.L : ℤ) ∣ s + P₀.age) →
          tabZ X' n P₀.age 0 s = P s) ∧
      (A.L ∣ n - m + P₀.age → X' = X ∧ Y' = Y) ∧
      (¬A.L ∣ n - m + P₀.age → ∀ s : ℤ, 0 < s + P₀.age → s < n →
        tabZ X' n P₀.age 0 s = P s) ∧
      (k ≤ e → (∀ i j, Y i j ≠ 0 → i + j ≤ n + e → k ∣ i ∧ k ∣ j) →
        OriginalStopPayload n e P₀.age (n - m) Q A.L p k q₀ h X Y X' Y') := by
  obtain ⟨k, P, T, X', Y', tr, k1, kL, kd, kn, e_lt, TA, Tw, Tσ, TC, _, Tx, nz,
    readF, perF, leastF, odd, least, negblank, posblank, changed, agreeX, agreeYstrict,
    agreeY, prof, sim, off, stop⟩ :=
    selected_primary_original_stop_narrow S.stopSetting pre A trace P₀
  exact ⟨k, P, T, X', Y', tr, k1, kL, kd, kn, e_lt, TA, Tw, Tσ, TC, Tx, nz,
    readF, perF, leastF, odd, least, negblank, posblank, changed, agreeX, agreeYstrict,
    agreeY, prof, sim, off, stop⟩

/-- The three honest outcomes of the stage-selection process. An earlier
failure is retained as such and is never relabeled as a positive primary. -/
inductive PrimarySelectionStop {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared h m Q p X Y) where
  | vanished (A : PrimaryStage h m n Q t D q₀ p l X Y)
      (trace : PrimaryRestartChainStop S pre A) (f : PrimaryFirstFailure A)
      (earlier : f.r < n - m) (small : D < q₀) (certificate : VanishedFirstFailure A f)
  | centeredExit (A : PrimaryStage h m n Q t D q₀ p l X Y)
      (trace : PrimaryRestartChainStop S pre A) (f : PrimaryFirstFailure A)
      (at_n : f.r = n - m) (small : D < q₀)
      (component : ∃ q : ℕ, ∃ G : ZMod A.L → HField,
        1 < q ∧ q < A.L ∧ q ∣ A.L ∧ q ∣ n - m ∧ G ≠ 0 ∧
        (∀ z, Periodic G z ↔ (q : ZMod A.L) ∣ z) ∧
        (∀ i : ℕ, 0 < i → i < n → (i : ZMod A.L) ≠ n →
          (i : ZMod A.L) ≠ (n - m - f.r : ℕ) → G i = Boxes.xw X m n i f.r))
  | fullGrid (A : PrimaryStage h m n Q t D q₀ p l X Y)
      (trace : PrimaryRestartChainStop S pre A) (full : Boxes.Grid N A.L (N + 1) X)
  | positive (A : PrimaryStage h m n Q t D q₀ p l X Y)
      (trace : PrimaryRestartChainStop S pre A) (P : PositivePrimary A)
      (reach : N - n < n - m + P.age)
      (cost : A.L ∣ n - m + P.age ∨ ¬A.L ∣ n - m + P.age)

/-- The same outcomes in the general two-box setting. -/
abbrev PrimarySelection {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.Setting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared h m Q p X Y) :=
  PrimarySelectionStop S.stopSetting pre

/-- The finite descent follows only certified actual restarts. This engine is
parametric in the equal-center reducer. -/
theorem select_primary_with_center {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared h m Q p X Y)
    (center : ∀ (A : PrimaryStage h m n Q t D q₀ p l X Y) (f : PrimaryFirstFailure A),
      f.r = n - m → D < q₀ ∨
        ∃ B' : PrimaryStage h m n Q t D q₀ p l X Y, Nonempty (CenterRestart A B')) :
    Nonempty (PrimarySelectionStop S pre) := by
  have main : ∀ L : ℕ, ∀ (A : PrimaryStage h m n Q t D q₀ p l X Y),
      A.L = L → PrimaryRestartChainStop S pre A → Nonempty (PrimarySelectionStop S pre) := by
    intro L
    induction L using Nat.strong_induction_on with
    | _ L ih =>
      intro A eq trace
      rcases classify_earlier_stage S A with through | ⟨f, before | at_n⟩
      · rcases classify_positive_stop S A through with full | ⟨P, reach, cost⟩
        · exact ⟨.fullGrid A trace full⟩
        · exact ⟨.positive A trace P reach cost⟩
      · rcases actual_early_restart S A f before with ⟨small, ⟨cert⟩⟩ | ⟨B', ⟨edge⟩⟩
        · exact ⟨.vanished A trace f before small cert⟩
        · exact ih B'.L (by have := edge.new_lt; have := edge.q_lt; omega) B' rfl
            (.early trace edge)
      · rcases center A f at_n with small | ⟨B', ⟨edge⟩⟩
        · exact ⟨.centeredExit A trace f at_n small (actual_failure_component S A f)⟩
        · exact ih B'.L (by have := edge.new_lt; omega) B' rfl (.centered trace edge)
  exact main l (initialPrimaryStageStop S pre) rfl .base

/-- The actual finite projected descent selects a certified stage or one of
the earlier, distinct exits; no additional centered-classifier hypothesis remains. -/
theorem select_actual_primary_stop {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared h m Q p X Y) :
    Nonempty (PrimarySelectionStop S pre) :=
  select_primary_with_center S pre (fun A f at_n => actual_center_restart S A f at_n)

/-- The actual finite descent in the general two-box setting. -/
theorem select_actual_primary {F B : Diagram} {N m n Q t D q₀ p l : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.Setting h m n Q t D q₀ p l W)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared h m Q p X Y) :
    Nonempty (PrimarySelection S pre) :=
  select_actual_primary_stop S.stopSetting pre

end SkewExistenceAyb.OriginalStop
