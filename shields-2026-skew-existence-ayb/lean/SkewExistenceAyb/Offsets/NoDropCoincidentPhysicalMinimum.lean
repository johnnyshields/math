/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentNegativeSecond

/-! The finite adjusted minimum on actual root and turned slab differences. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Slab SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset Matrix

/-- A side and two bounded slab openings, with two bounded private-slab positions. -/
abbrev PhysicalSlabSample (N b c : ℕ) :=
  Bool × Fin (N + 1) × Fin (N + 1) × Fin (b - c - 1) × Fin (b - c - 1)

/-- Individual kernel on the actual word or on its turn, at physical coordinates. -/
noncomputable def physicalSideEntry {F B : Diagram} {N : ℕ}
    (h : Coequal F B N) (turn : Bool) (i j : ℕ) : HField :=
  if turn then ent (cM h.rot.left h.rot.span_left) i (N - j)
  else ent (cM h.left h.span_left) i (N - j)

/-- Actual pair of fitted, aligned free-or-leaf slabs and a differing entry.
The coordinates may be in either order. -/
def PhysicalSlabAdmissible {F B : Diagram} {N b c : ℕ}
    (h : Coequal F B N) (p : PhysicalSlabSample N b c) : Prop :=
  let (turn, m, m', i, j) := p
  let A := if turn then rotate F else F
  b ∣ m.val ∧ b ∣ m'.val ∧
  m.val + c + (b - c - 1) + c < N ∧
  m'.val + c + (b - c - 1) + c < N ∧
  RootSlabAt A N b c (m.val + c) ∧ RootSlabAt A N b c (m'.val + c) ∧
  physicalSideEntry h turn (m.val + c + 1 + i.val) (m.val + c + 1 + j.val) ≠
    physicalSideEntry h turn (m'.val + c + 1 + i.val) (m'.val + c + 1 + j.val)

/-- The actual adjusted length plus the lesser of the two real endpoint delays.
The common slab phase is `c`, so the phases are `c+1+i` and `1+j`. -/
noncomputable def physicalSlabCost {N b c : ℕ} (Fu : ℕ → ZMod b → HField)
    (p : PhysicalSlabSample N b c) : WithTop ℤ :=
  let (_, _, _, i, j) := p
  let w := min (delayAt Fu ((c + 1 + i.val : ℕ) : ZMod b))
        (delayAt Fu ((1 + j.val : ℕ) : ZMod b))
  if w < b then (((i.val : ℤ) + c - j.val + w : ℤ) : WithTop ℤ) else ⊤

/-- Shifting each profile's argument does not change any translation period,
so the real delay used in the minimum is the manuscript's delay for `P_u`. -/
theorem shifted_profile_period_iff {b H u : ℕ} [NeZero b]
    (Fu : ℕ → ZMod b → HField) (a : ZMod b) :
    Function.Periodic (coincidentShiftedProfile Fu H u) a ↔
      Function.Periodic (Fu u) a := by
  constructor
  · intro per x
    have e := per (x - u + H)
    unfold coincidentShiftedProfile at e
    have one : (x - u + H) + a + u - H = x + a := by ring
    have two : x - u + H + u - H = x := by ring
    rwa [one, two] at e
  · intro per x
    unfold coincidentShiftedProfile
    have e := per (x + u - H)
    have one : x + a + u - H = (x + u - H) + a := by ring
    rwa [one]

theorem shifted_profile_delay_eq {b H : ℕ} [NeZero b]
    (Fu : ℕ → ZMod b → HField) (a : ZMod b) :
    delayAt (fun u => coincidentShiftedProfile Fu H u) a = delayAt Fu a := by
  classical
  unfold delayAt
  simp only [shifted_profile_period_iff]

/-- A nonempty finite set of genuine physical differences has an attained
minimum, including both orientations and both signs of the ordinary reach. -/
theorem physical_slab_minimum_exists {F B : Diagram} {N b c : ℕ}
    (h : Coequal F B N) (Fu : ℕ → ZMod b → HField)
    (witness : ∃ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p) :
    ∃ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p ∧
      ∀ q : PhysicalSlabSample N b c, PhysicalSlabAdmissible h q →
        physicalSlabCost Fu p ≤ physicalSlabCost Fu q := by
  classical
  let candidates : Finset (PhysicalSlabSample N b c) :=
    Finset.univ.filter (PhysicalSlabAdmissible h)
  let costs := candidates.image (physicalSlabCost Fu)
  have live : costs.Nonempty := by
    obtain ⟨p, hp⟩ := witness
    exact ⟨physicalSlabCost Fu p, Finset.mem_image.mpr ⟨p, by simp [candidates, hp], rfl⟩⟩
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp (Finset.min'_mem costs live)
  refine ⟨p, (Finset.mem_filter.mp hp).2, ?_⟩
  intro q hq
  rw [he]
  exact Finset.min'_le costs (physicalSlabCost Fu q)
    (Finset.mem_image.mpr ⟨q, by simp [candidates, hq], rfl⟩)

/-- A selected minimum prices any actual root slab difference with the two
literal endpoint delays, including a below-diagonal mixed entry. -/
theorem physical_minimum_prices_root {F B : Diagram} {N H b c : ℕ}
    (h : Coequal F B N) (Fu : ℕ → ZMod b → HField)
    (bound : ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
      ((H : ℤ) : WithTop ℤ) ≤ physicalSlabCost Fu p)
    (Hb : H ≤ b) {m m' x j : ℕ} (mb : b ∣ m) (mb' : b ∣ m')
    (fit : m + c + (b - c - 1) + c < N)
    (fit' : m' + c + (b - c - 1) + c < N)
    (atM : RootSlabAt F N b c (m + c)) (atM' : RootSlabAt F N b c (m' + c))
    (cx : c < x) (xb : x < b) (cj : c < j) (jb : j < b) (adjusted : j ≤ x + c)
    (ne : ent (cM h.left h.span_left) (m + x) (N - (m + j)) ≠
      ent (cM h.left h.span_left) (m' + x) (N - (m' + j))) :
    H ≤ (x + c - j) + min (delayAt Fu (x : ZMod b)) (delayAt Fu ((j - c : ℕ) : ZMod b)) := by
  let p : PhysicalSlabSample N b c :=
    (false, ⟨m, by omega⟩, ⟨m', by omega⟩,
      ⟨x - c - 1, by omega⟩, ⟨j - c - 1, by omega⟩)
  have px : c + 1 + (x - c - 1) = x := by omega
  have pj : c + 1 + (j - c - 1) = j := by omega
  have cost1 : (x - c - 1) + c - (j - c - 1) = x + c - j := by omega
  have cost2 : 1 + (j - c - 1) = j - c := by omega
  have candidate : PhysicalSlabAdmissible h p := by
    dsimp [PhysicalSlabAdmissible, p, physicalSideEntry]
    refine ⟨mb, mb', fit, fit', atM, atM', ?_⟩
    simpa only [Nat.add_assoc, px, pj] using ne
  have priced := bound p candidate
  dsimp [physicalSlabCost, p] at priced
  rw [px, cost2] at priced
  by_cases finite : min (delayAt Fu (x : ZMod b)) (delayAt Fu ((j - c : ℕ) : ZMod b)) < b
  · simp only [finite, ↓reduceIte] at priced
    change ((H : ℤ) : WithTop ℤ) ≤
      (((x - c - 1 : ℕ) : ℤ) + c - (j - c - 1 : ℕ) +
        (min (delayAt Fu (x : ZMod b)) (delayAt Fu ((j - c : ℕ) : ZMod b)) : ℕ) : ℤ) at priced
    have pricedInt : (H : ℤ) ≤ ((x - c - 1 : ℕ) : ℤ) + c - (j - c - 1 : ℕ) +
        (min (delayAt Fu (x : ZMod b)) (delayAt Fu ((j - c : ℕ) : ZMod b)) : ℕ) :=
      WithTop.coe_le_coe.mp priced
    have castAdj : ((x - c - 1 : ℕ) : ℤ) + c - (j - c - 1 : ℕ) =
        ((x + c - j : ℕ) : ℤ) := by omega
    rw [castAdj] at pricedInt
    exact_mod_cast pricedInt
  · omega

/-- If the attained physical minimum has value H, every fitted changed corner
has phase in the exact earlier-period subgroup. -/
theorem physical_minimum_root_corner {F B : Diagram} {N H b c d L : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (groupEq : EarlierPeriodSubgroup (H := H) Fu = Slab.H b L)
    (bound : ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
      ((H : ℤ) : WithTop ℤ) ≤ physicalSlabCost Fu p)
    {m m' q : ℕ} (mb : b ∣ m) (mb' : b ∣ m')
    (fit : m + c + (b - c - 1) + c < N)
    (fit' : m' + c + (b - c - 1) + c < N)
    (atM : RootSlabAt F N b c (m + c)) (atM' : RootSlabAt F N b c (m' + c))
    (cq : c < q) (fitCorner : q + c < b)
    (ne : ent (cM h.left h.span_left) (m + q) (N - (m + q + c)) ≠
      ent (cM h.left h.span_left) (m' + q) (N - (m' + q + c))) :
    (q : ZMod b) ∈ Slab.H b L := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have Hb : H ≤ b := by have := S.step; omega
  have priced := physical_minimum_prices_root h Fu bound Hb mb mb' fit fit' atM atM'
    (x := q) (j := q + c) cq (by omega) (by omega) fitCorner (by omega)
    (by simpa only [Nat.add_assoc] using ne)
  have delay : H ≤ delayAt Fu (q : ZMod b) := by
    have jc : q + c - c = q := Nat.add_sub_cancel q c
    rw [jc, min_self] at priced
    omega
  rw [← groupEq, ← delay_ge_iff_earlier_subgroup Hb]
  exact delay

/-- The exact physical second-weight pair, with its genuine common aligned
slab origin and both slab-fit inequalities retained. -/
theorem negative_second_aligned_physical_pair {F B : Diagram}
    {N H Q b c d u : ℕ} [NeZero b] [NeZero d] {h : Coequal F B N}
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (bQ : b ≤ Q) (room : 2 * Q + 3 * b + c ≤ N) (a t : ZMod b)
    (negative : c + u < H) :
    ∃ m : ℕ, b ∣ m ∧
      m + b + c + (b - c - 1) + c < N ∧
      offSubgroupSecondWeight S a t u =
        ent (cM h.left h.span_left) (m + (a + t).val)
          (N - (m + (a + t).val - (H - (c + u)))) -
        ent (cM h.left h.span_left) (m + b + (a + t).val)
          (N - (m + b + (a + t).val - (H - (c + u)))) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have rv := ZMod.val_lt (a + t)
  let z := b + a.val + t.val
  let r := (a + t).val
  let m := z - r
  have zclass : (z : ZMod b) = a + t := by
    dsimp [z]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have rem : z % b = r := by
    have v := congrArg ZMod.val zclass
    simpa only [ZMod.val_natCast] using v
  have mb : b ∣ m := by dsimp [m]; rw [← rem]; exact Nat.dvd_sub_mod z
  have mr : m + r = z := by dsimp [m, r, z]; omega
  have mz' : m + b + r = 2 * b + a.val + t.val := by dsimp [z] at mr; omega
  refine ⟨m, mb, by dsimp [m, z]; omega, ?_⟩
  have physical := (off_subgroup_negative_reach_physical S bQ room a t negative).2
  rw [physical]
  dsimp [r, z] at mr
  dsimp [r] at mz'
  rw [mr, mz']

/-- A witnessed actual width-c root corner makes the finite physical minimum
nonempty; no sampled upper-only surrogate is used. -/
theorem physical_minimum_from_root_corner {F B : Diagram} {N b c : ℕ}
    (h : Coequal F B N) (Fu : ℕ → ZMod b → HField)
    {m m' q : ℕ} (mb : b ∣ m) (mb' : b ∣ m')
    (fit : m + c + (b - c - 1) + c < N)
    (fit' : m' + c + (b - c - 1) + c < N)
    (atM : RootSlabAt F N b c (m + c)) (atM' : RootSlabAt F N b c (m' + c))
    (cq : c < q) (fitCorner : q + c < b)
    (ne : ent (cM h.left h.span_left) (m + q) (N - (m + q + c)) ≠
      ent (cM h.left h.span_left) (m' + q) (N - (m' + q + c))) :
    ∃ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p ∧
      ∀ r : PhysicalSlabSample N b c, PhysicalSlabAdmissible h r →
        physicalSlabCost Fu p ≤ physicalSlabCost Fu r := by
  apply physical_slab_minimum_exists h Fu
  let p : PhysicalSlabSample N b c :=
    (false, ⟨m, by omega⟩, ⟨m', by omega⟩,
      ⟨q - c - 1, by omega⟩, ⟨q - 1, by omega⟩)
  refine ⟨p, ?_⟩
  have px : c + 1 + (q - c - 1) = q := by omega
  have pj : c + 1 + (q - 1) = q + c := by omega
  dsimp [PhysicalSlabAdmissible, p, physicalSideEntry]
  refine ⟨mb, mb', fit, fit', atM, atM', ?_⟩
  simpa only [Nat.add_assoc, px, pj] using ne

/-- At selected physical minimum H, an actual same-slab second weight has
zero multiplier. Both minimum comparisons are made on the exact real corner
and mixed-entry windows produced by the signed factorization. -/
theorem selected_physical_minimum_second_multiplier {F B : Diagram}
    {N H Q b c d L u : ℕ} [NeZero b] [NeZero d]
    (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (groupEq : EarlierPeriodSubgroup (H := H) Fu = Slab.H b L)
    (picked : PhysicalSlabSample N b c)
    (selected : PhysicalSlabAdmissible h picked ∧ physicalSlabCost Fu picked = ((H : ℤ) : WithTop ℤ) ∧
      ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
        physicalSlabCost Fu picked ≤ physicalSlabCost Fu p)
    (a t : ZMod b) (ha : a ∈ Slab.H b L) (tOutside : t ∉ Slab.H b L)
    (perA : Function.Periodic (Fu u) a) (negative : c + u < H)
    (sameSlab : c + (H - (c + u)) < (a + t).val)
    (changed : offSubgroupSecondWeight S a t u ≠ 0) :
    coincidentShiftedProfile Fu H u t = 0 := by
  have bound : ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
      ((H : ℤ) : WithTop ℤ) ≤ physicalSlabCost Fu p := by
    intro p hp
    rw [← selected.2.1]
    exact selected.2.2 p hp
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have rv := ZMod.val_lt (a + t)
  have uH : u < H := by omega
  let r := (a + t).val
  let k := H - (c + u)
  let z := r - (H - u)
  have rz : z + (H - u) = r := by dsimp [z, r, k] at *; omega
  have z0 : 0 < z := by dsimp [z, r] at *; omega
  obtain ⟨m, mb, fit', physical⟩ :=
    negative_second_aligned_physical_pair S bQ room a t negative
  have mb' : b ∣ m + b := dvd_add mb (dvd_refl b)
  have fit : m + c + (b - c - 1) + c < N := by omega
  have ph1 : ((m + c : ℕ) : ZMod b) = c := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 mb, zero_add]
  have ph2 : ((m + b + c : ℕ) : ZMod b) = c := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 mb', zero_add]
  have atM := natural_root_slab_at_of_phase h S head headRot bQ dvd room short growth ph1 fit
  have atM' := natural_root_slab_at_of_phase h S head headRot bQ dvd room short growth ph2 fit'
  obtain ⟨ref, ⟨P⟩, ⟨R⟩⟩ :=
    natural_signed_aligned_pair h S head headRot bQ dvd room short growth mb fit'
  let i : Fin (b - c - 1) := ⟨r - c - 1, by dsimp [r]; omega⟩
  let j : Fin (b - c - 1) := ⟨r - k - c - 1, by dsimp [r, k]; omega⟩
  have p := P.read i j
  have p' := R.read i j
  have pi : m + c + 1 + i.val = m + r := by dsimp [i]; omega
  have pi' : m + b + c + 1 + i.val = m + b + r := by dsimp [i]; omega
  have pj : m + c + 1 + j.val = m + r - k := by dsimp [j, k] at *; omega
  have pj' : m + b + c + 1 + j.val = m + b + r - k := by dsimp [j, k] at *; omega
  rw [pi, pj] at p
  rw [pi', pj'] at p'
  have read : offSubgroupSecondWeight S a t u = (wK P.window - wK R.window) i j := by
    rw [physical]
    change ent (cM h.left h.span_left) (m + r) (N - (m + r - k)) -
      ent (cM h.left h.span_left) (m + b + r) (N - (m + b + r - k)) = _
    rw [p, p', Matrix.sub_apply]
  have ne : (wK P.window - wK R.window) i j ≠ 0 := by rw [← read]; exact changed
  have adj : i.val + c - j.val = H - u := by dsimp [i, j, k] at *; omega
  obtain ⟨x, y, xy, grid, left, right, factor, corner, mixed1, mixed2, unique⟩ :=
    signed_root_slab_corner P R ne (by dsimp [i, j]; omega) (by rw [adj]; omega)
  let q := c + 1 + x.val
  have qc : c < q := by dsimp [q]; omega
  have qfit : q + c < b := by dsimp [q]; have := y.isLt; omega
  have qlo : z ≤ q := by dsimp [z, r, q, j, k] at *; omega
  have qhi : q ≤ r := by dsimp [r, q, i] at *; omega
  have pc := P.read x y
  have rc := R.read x y
  have pcrow : m + c + 1 + x.val = m + q := by dsimp [q]; omega
  have rcrow : m + b + c + 1 + x.val = m + b + q := by dsimp [q]; omega
  have pccol : m + c + 1 + y.val = m + q + c := by dsimp [q]; omega
  have rccol : m + b + c + 1 + y.val = m + b + q + c := by dsimp [q]; omega
  rw [pcrow, pccol] at pc
  rw [rcrow, rccol] at rc
  have physicalCorner :
      ent (cM h.left h.span_left) (m + q) (N - (m + q + c)) ≠
        ent (cM h.left h.span_left) (m + b + q) (N - (m + b + q + c)) := by
    intro eq
    apply corner
    rw [Matrix.sub_apply, sub_eq_zero]
    exact pc.symm.trans (eq.trans rc)
  have qL := physical_minimum_root_corner S groupEq bound mb mb' fit fit' atM atM'
    qc qfit physicalCorner
  have qlt : q < r := by
    by_contra bad
    have eq : q = r := by omega
    have sumMem : a + t ∈ Slab.H b L := by
      simpa only [eq, r, ZMod.natCast_zmod_val] using qL
    have tmem := (Slab.H b L).sub_mem sumMem ha
    exact tOutside (by simpa only [add_sub_cancel_left] using tmem)
  have pm := P.read x j
  have rm := R.read x j
  have pmcol : m + c + 1 + j.val = m + (z + c) := by dsimp [j, z, r, k] at *; omega
  have rmcol : m + b + c + 1 + j.val = m + b + (z + c) := by dsimp [j, z, r, k] at *; omega
  rw [pcrow, pmcol] at pm
  rw [rcrow, rmcol] at rm
  have physicalMixed :
      ent (cM h.left h.span_left) (m + q) (N - (m + (z + c))) ≠
        ent (cM h.left h.span_left) (m + b + q) (N - (m + b + (z + c))) := by
    intro eq
    apply mixed2
    rw [Matrix.sub_apply, sub_eq_zero]
    exact pm.symm.trans (eq.trans rm)
  have priced := physical_minimum_prices_root h Fu bound (by omega) mb mb' fit fit' atM atM'
    (x := q) (j := z + c) qc (by omega) (by omega) (by dsimp [z, r] at *; omega)
    (by omega) physicalMixed
  have delay : u + 1 ≤ delayAt Fu (z : ZMod b) := by
    have bound' := (min_le_right (delayAt Fu (q : ZMod b)) (delayAt Fu (z : ZMod b)))
    have sub : z + c - c = z := Nat.add_sub_cancel z c
    rw [sub] at priced
    dsimp [z, r] at *
    omega
  have period := ((le_delayAt (show u + 1 ≤ b by omega)).1 delay) u (by omega)
  have blank := coincident_lower_zero_class S uH
  have startCast : (z : ZMod b) = a + t + u - H := by
    dsimp [z, r]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
    ring
  have startZero : Fu u (a + t + u - H) = 0 := by
    have v := period 0
    rw [startCast] at v
    simpa only [zero_add, blank] using v
  have v := perA (t + u - H)
  have eq : t + u - H + a = a + t + u - H := by ring
  unfold coincidentShiftedProfile
  rw [eq, startZero] at v
  exact v.symm

/-- The actual same-slab second lower-arm summand is zero at the selected
physical minimum H, with no additional minimum-premise binders. -/
theorem selected_physical_minimum_second_term_zero {F B : Diagram}
    {N H Q b c d L u : ℕ} [NeZero b] [NeZero d]
    (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (groupEq : EarlierPeriodSubgroup (H := H) Fu = Slab.H b L)
    (picked : PhysicalSlabSample N b c)
    (selected : PhysicalSlabAdmissible h picked ∧ physicalSlabCost Fu picked = ((H : ℤ) : WithTop ℤ) ∧
      ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
        physicalSlabCost Fu picked ≤ physicalSlabCost Fu p)
    (a t : ZMod b) (ha : a ∈ Slab.H b L) (tOutside : t ∉ Slab.H b L)
    (perA : Function.Periodic (Fu u) a) (negative : c + u < H)
    (sameSlab : c + (H - (c + u)) < (a + t).val) :
    coincidentShiftedProfile Fu H u t * offSubgroupSecondWeight S a t u = 0 := by
  by_cases zero : offSubgroupSecondWeight S a t u = 0
  · rw [zero, mul_zero]
  · have multiplier := selected_physical_minimum_second_multiplier h S head headRot bQ dvd room
      short growth groupEq picked selected a t ha tOutside perA negative sameSlab zero
    rw [multiplier, zero_mul]

/-- On a fully fitted middle off-subgroup coset every strictly negative
second-arm term is paid at the selected physical minimum H. -/
theorem selected_middle_coset_negative_second_terms_zero {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (groupEq : EarlierPeriodSubgroup (H := H) Fu = Slab.H b L)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b)
    (ha : a ∈ Slab.H b L) (tOutside : t ∉ Slab.H b L)
    (middleLo : H < t.val % L) (middleHi : t.val % L + H < L)
    (picked : PhysicalSlabSample N b c)
    (selected : PhysicalSlabAdmissible h picked ∧ physicalSlabCost Fu picked = ((H : ℤ) : WithTop ℤ) ∧
      ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
        physicalSlabCost Fu picked ≤ physicalSlabCost Fu p) :
    ∀ u, c + u < H →
      coincidentShiftedProfile Fu H u t * offSubgroupSecondWeight S a t u = 0 := by
  have same : (a + t) - t ∈ Slab.H b L := by simpa using ha
  have target := coincident_middle_coset_fits H0 HL Lb t (a + t) middleLo middleHi same
  have earlier : a ∈ EarlierPeriodSubgroup (H := H) Fu := by rw [groupEq]; exact ha
  intro u negative
  have perA : Function.Periodic (Fu u) a := earlier u (by omega)
  have sameSlab : c + (H - (c + u)) < (a + t).val := by omega
  exact selected_physical_minimum_second_term_zero h S head headRot bQ dvd room short growth
    groupEq picked selected a t ha tOutside perA negative sameSlab

/-- The exact fitted middle-coset lower residual now consists solely of its
first-weight terms. Their class summation is not assumed or performed. -/
theorem selected_middle_coset_first_residual {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (groupEq : EarlierPeriodSubgroup (H := H) Fu = Slab.H b L)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (tOutside : t ∉ Slab.H b L)
    (middleLo : H < t.val % L) (middleHi : t.val % L + H < L)
    (picked : PhysicalSlabSample N b c)
    (selected : PhysicalSlabAdmissible h picked ∧
      physicalSlabCost Fu picked = ((H : ℤ) : WithTop ℤ) ∧
      ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
        physicalSlabCost Fu picked ≤ physicalSlabCost Fu p) :
    offSubgroupLowerResidual S a t =
      ∑ u ∈ (range H).filter (fun u => c + u < H),
        (coincidentShiftedProfile Fu H u (t + H - u) -
          coincidentShiftedProfile Fu H u t) * offSubgroupFirstWeight S a t u := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have Hb : H ≤ b := by have := S.step; omega
  have earlier : a ∈ EarlierPeriodSubgroup (H := H) Fu := by rw [groupEq]; exact ha
  have delay : H ≤ delayAt Fu a := (delay_ge_iff_earlier_subgroup Hb a).2 earlier
  have same : t - t ∈ Slab.H b L := by simp
  have fit := coincident_middle_coset_fits H0 HL Lb t t middleLo middleHi same
  have out : a + t ≠ 0 := by
    intro eq
    have zeroMem : a + t ∈ Slab.H b L := by rw [eq]; exact (Slab.H b L).zero_mem
    have tmem := (Slab.H b L).sub_mem zeroMem ha
    exact tOutside (by simpa only [add_sub_cancel_left] using tmem)
  rw [off_subgroup_lower_residual_negative S head headRot bQ dvd room short growth HL Lb
    a t a0 ha out fit.1 fit.2 delay]
  apply Finset.sum_congr rfl
  intro u hu
  have negative := (Finset.mem_filter.mp hu).2
  have zero := selected_middle_coset_negative_second_terms_zero h S H0 head headRot bQ dvd
    room short growth groupEq HL Lb a t ha tOutside middleLo middleHi picked selected u negative
  rw [zero, add_zero]

end SkewExistenceAyb.Offsets
