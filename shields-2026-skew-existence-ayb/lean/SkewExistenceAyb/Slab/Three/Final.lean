/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Final
import SkewExistenceAyb.Slab.Three.Family
import SkewExistenceAyb.Slab.Three.Rest

/-!
# The short slab with three slabs

`lem:short-slab` for `0 < c < d`, `e < d`, for words with at least three slabs.  Words with fewer
slabs are placed in longer ones: `short_slab_of_placements`.
-/

namespace SkewExistenceAyb.Slab.Three

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

variable {F G F' G' : Diagram} {l l' m m' n e b c d D : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- The pairs of slabs away from both ends. -/
abbrev Triples (m m' : ℕ) : Type :=
  {a : ℕ × ℕ // 1 ≤ a.1 ∧ a.1 + 2 ≤ m ∧ 1 ≤ a.2 ∧ a.2 + 2 ≤ m'}

/-- **The turned domains** satisfy what the straight ones do, with the lists `-Q`. -/
theorem SlabDomains.rot {Q : ℕ → ZMod b → HField} {p p' : ℕ}
    (S : SlabDomains h h' hreach hreach' b c D n p p' Q) (hc : c < b) :
    SlabDomains h.rot h'.rot (reach_rot hreach) (reach_rot hreach') b c D n
      (l - (p + n + 1)) (l' - (p' + n + 1)) fun u s => -Q u s := by
  have room := S.room
  have room' := S.room'
  have low := S.low
  have low' := S.low'
  have reads : ∀ {m : ℕ} {E E₀ : Diagram} {g : Coequal E E₀ m}
      {gr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g.xM i j = 0},
      ReadsOff (g.board e gr) b (((c : ℤ) - e : ℤ) : ZMod b) Q →
      ReadsOff (g.rot.board e (reach_rot gr)) b (((c : ℤ) - e : ℤ) : ZMod b)
        fun u s => -Q u s := by
    intro m E E₀ g gr R u hu i il f1 f2 ex
    have arm : (g.rot.board e (reach_rot gr)).arm u i = -(g.board e gr).arm u i := by
      change armF (SkewExistenceAyb.ent g.rot.xM) m e u i
        = -armF (SkewExistenceAyb.ent g.xM) m e u i
      unfold armF
      split_ifs
      · exact g.ent_rot _ _
      · rw [neg_zero]
    rw [arm, R u hu i il f1 f2 ex]
  have slabs : SlabsAgree (h.rot.board e (reach_rot hreach))
      (h'.rot.board e (reach_rot hreach')) b c := by
    intro j j' x y hj hj' hx hy hxy
    change (j + 1) * b + c ≤ l at hj
    change (j' + 1) * b + c ≤ l' at hj'
    have turn : ∀ {m : ℕ} {E : Diagram}, HeadCuts E m b c → ∀ j, (j + 1) * b + c ≤ m →
        ∃ k, (k + 1) * b + c ≤ m ∧
          (m : ℤ) - (j * b + y : ℕ) = (k * b + (b + c - y) : ℕ) ∧
          (m : ℤ) - (j * b + x : ℕ) = (k * b + (b + c - x) : ℕ) := by
      intro m E H j hj
      obtain ⟨q, hq⟩ := H.form
      have jq : j + 1 ≤ q := by
        by_contra c'
        have := Nat.mul_le_mul_right b (show q + 1 ≤ j + 1 by omega)
        rw [Nat.succ_mul] at this
        omega
      refine ⟨q - (j + 1), ?_, ?_, ?_⟩
      · have := Nat.mul_le_mul_right b (show q - (j + 1) + 1 ≤ q by omega)
        omega
      all_goals
        have e1 : (q - (j + 1)) * b + j * b + b = m - c := by
          have e2 : q - (j + 1) + (j + 1) = q := by omega
          have e3 := congrArg (· * b) e2
          simp only [Nat.add_mul, one_mul] at e3
          omega
        have : c ≤ m := by omega
        omega
    obtain ⟨k, hk, a1, a2⟩ := turn S.cuts j hj
    obtain ⟨k', hk', a1', a2'⟩ := turn S.cuts' j' hj'
    rw [ent_board_rot, ent_board_rot]
    change (h.board e hreach).ent ((l : ℤ) - (j * b + y : ℕ)) ((l : ℤ) - (j * b + x : ℕ))
      = (h'.board e hreach').ent ((l' : ℤ) - (j' * b + y : ℕ)) ((l' : ℤ) - (j' * b + x : ℕ))
    rw [a1, a2, a1', a2']
    exact S.slabs k k' (b + c - y) (b + c - x) hk hk' (by omega) (by omega) (by omega)
  have long : ∀ x r : ℤ, (b : ℤ) + c + 1 - D ≤ r →
      (h.rot.board e (reach_rot hreach)).ent x (x + r) = 0 ∧
      (h'.rot.board e (reach_rot hreach')).ent x (x + r) = 0 := by
    intro x r hr
    constructor
    all_goals
      rw [ent_board_rot]
    · have := (S.long ((l : ℤ) - (x + r)) r hr).1
      rwa [show (l : ℤ) - (x + r) + r = l - x by ring] at this
    · have := (S.long ((l' : ℤ) - (x + r)) r hr).2
      rwa [show (l' : ℤ) - (x + r) + r = l' - x by ring] at this
  refine
    { cuts := S.cuts.rotate h.left h.span_left hc
      cuts' := S.cuts'.rotate h'.left h'.span_left hc
      units := CommonUnits.rotate S.units
      reads := reads S.reads
      reads' := reads S.reads'
      slabs := slabs
      long := long
      strips := fun t t0 tb x xb => ?_
      low := by omega
      low' := by omega
      room := by omega
      room' := by omega }
  have H := S.strips t t0 tb x xb
  constructor
  · rw [ent_board_rot, ent_board_rot]
    exact H.2
  · have a : (h.rot.board e (reach_rot hreach)).ent ((l : ℤ) - t) ((l : ℤ) - x)
        = (h.board e hreach).ent x t := by
      rw [ent_board_rot, sub_sub_cancel, sub_sub_cancel]
    have a' : (h'.rot.board e (reach_rot hreach')).ent ((l' : ℤ) - t) ((l' : ℤ) - x)
        = (h'.board e hreach').ent x t := by
      rw [ent_board_rot, sub_sub_cancel, sub_sub_cancel]
    rw [a, a']
    exact H.1

set_option maxHeartbeats 800000 in
-- one long case analysis, with many arithmetic side goals
/-- **`lem:short-slab`** (`0 < c < d`, `e < d`, either sign of `c - e`).  The two words have
    separated heads, ordered end
bounds against the first head on both headings, common low units, the lists `eq:slab-period`, and
slab comparisons with equal upper triangles off the corners `(x, x + c)`; the end strips agree and
every slab has the same complete square as one two slabs from the ends.  Then all slabs of the two
words have equal kernels and masks. -/
theorem short_slab_of_assumptions [NeZero b] {Q : ℕ → ZMod b → HField}
    (hQ : SlabLists b d c e Q) (c0 : 0 < c) (hcd : c < d) (hcb : c < b)
    (hlm : l = m * b + c) (hlm' : l' = m' * b + c) (m3 : 3 ≤ m) (m3' : 3 ≤ m')
    (cuts : HeadCuts F l b c) (cuts' : HeadCuts F' l' b c)
    (units : CommonUnits h.left h'.left b)
    (reads : ReadsOff (h.board e hreach) b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (reads' : ReadsOff (h'.board e hreach') b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (upper : ∀ j j', j < m → j' < m' →
      ∀ (w : Window h.left h.span_left (j * b + c) (b - c - 1))
        (w' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)),
        CornersOnly w w' c d (c + 1))
    (hgrowth : SlabStep b d c e Q b)
    (blank : ∀ u < b, ∀ v : ℕ, u < v → v + c ≤ e → Q u (-(v : ZMod b)) = 0)
    (masks : ∀ (v : Window h.left h.span_left 0 (b - 1))
      (v' : Window h'.left h'.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (rmasks : ∀ (v : Window h.rot.left h.rot.span_left 0 (b - 1))
      (v' : Window h'.rot.left h'.rot.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (bounds : HeadBounds F F l b c) (bounds' : HeadBounds F F' l' b c)
    (rbounds : HeadBounds (rotate F) (rotate F) l b c)
    (rbounds' : HeadBounds (rotate F) (rotate F') l' b c)
    (placed : ∀ j < m, ∀ w : Window h.left h.span_left (j * b + c) (b - c - 1),
      ∃ j₁, 1 ≤ j₁ ∧ j₁ + 2 ≤ m ∧
        ∀ w₁ : Window h.left h.span_left (j₁ * b + c) (b - c - 1), wK w = wK w₁)
    (placed' : ∀ j < m', ∀ w : Window h'.left h'.span_left (j * b + c) (b - c - 1),
      ∃ j₁, 1 ≤ j₁ ∧ j₁ + 2 ≤ m' ∧
        ∀ w₁ : Window h'.left h'.span_left (j₁ * b + c) (b - c - 1), wK w = wK w₁)
    {j j' : ℕ} (hj : j < m) (hj' : j' < m')
    (w₀ : Window h.left h.span_left (j * b + c) (b - c - 1))
    (w₀' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)) :
    wK w₀ = wK w₀' ∧ wS w₀ = wS w₀' ∧ wP w₀ = wP w₀' := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have complete : ∀ {k : ℕ}, (k + 1) * b + c ≤ l → k < m := fun {k} hk => by
    by_contra c'
    have := Nat.mul_le_mul_right b (show m + 1 ≤ k + 1 by omega)
    rw [Nat.add_mul m, one_mul] at this
    omega
  have complete' : ∀ {k : ℕ}, (k + 1) * b + c ≤ l' → k < m' := fun {k} hk => by
    by_contra c'
    have := Nat.mul_le_mul_right b (show m' + 1 ≤ k + 1 by omega)
    rw [Nat.add_mul m', one_mul] at this
    omega
  have full : ∀ {k M : ℕ}, k < M → (k + 1) * b + c ≤ M * b + c := fun hk =>
    Nat.add_le_add_right (Nat.mul_le_mul_right b hk) c
  have S₀ : ∀ k, k < m → Window h.left h.span_left (k * b + c) (b - c - 1) := fun k hk =>
    slabWindow cuts h.left h.span_left hcb k (hlm ▸ full hk)
  have S₀' : ∀ k, k < m' → Window h'.left h'.span_left (k * b + c) (b - c - 1) := fun k hk =>
    slabWindow cuts' h'.left h'.span_left hcb k (hlm' ▸ full hk)
  have U : CommonUnits h.left h'.left (b - c - 1) :=
    ⟨fun k hk => units.left k (by omega), fun k hk => units.right k (by omega)⟩
  have finish : wK w₀ = wK w₀' → wK w₀ = wK w₀' ∧ wS w₀ = wS w₀' ∧ wP w₀ = wP w₀' :=
    fun eq => ⟨eq, masks_eq_of_wK_eq w₀ w₀' U eq⟩
  apply finish
  by_cases differ : ∃ (k k' : ℕ) (hk : k < m) (hk' : k' < m') (x y : Fin (b - c - 1)),
      y.val = x.val + c ∧ wK (S₀ k hk) x y ≠ wK (S₀' k' hk') x y
  swap
  · refine wK_eq_of_corners w₀ w₀' U (upper j j' hj hj' w₀ w₀') fun x y hy _ => ?_
    by_contra c'
    exact differ ⟨j, j', hj, hj', x, y, hy, c'⟩
  -- the residues of the varying corners
  classical
  set V : Finset ℕ := (range b).filter fun v => ∃ (k k' : ℕ) (hk : k < m) (hk' : k' < m')
    (x y : Fin (b - c - 1)), y.val = x.val + c ∧ c + 1 + x.val = v ∧
      wK (S₀ k hk) x y ≠ wK (S₀' k' hk') x y with hV
  have inV : ∀ (k k' : ℕ) (hk : k < m) (hk' : k' < m') (x y : Fin (b - c - 1)),
      y.val = x.val + c → wK (S₀ k hk) x y ≠ wK (S₀' k' hk') x y → c + 1 + x.val ∈ V := by
    intro k k' hk hk' x y hy ne
    have := x.isLt
    exact mem_filter.2 ⟨mem_range.2 (by omega), k, k', hk, hk', x, y, hy, rfl, ne⟩
  have neV : V.Nonempty := by
    obtain ⟨k, k', hk, hk', x, y, hy, ne⟩ := differ
    exact ⟨_, inV k k' hk hk' x y hy ne⟩
  obtain ⟨v₁, hv₁⟩ : ∃ v, v = V.min' neV := ⟨_, rfl⟩
  obtain ⟨v₂, hv₂⟩ : ∃ v, v = V.max' neV := ⟨_, rfl⟩
  have v1V : v₁ ∈ V := hv₁ ▸ V.min'_mem neV
  have v2V : v₂ ∈ V := hv₂ ▸ V.max'_mem neV
  have v12 : v₁ ≤ v₂ := hv₁ ▸ V.min'_le _ v2V
  -- corners and their cuts
  have corner : ∀ (k k' : ℕ) (hk : k < m) (hk' : k' < m') (x y : Fin (b - c - 1)), x ≤ y →
      wK (S₀ k hk) x y ≠ wK (S₀' k' hk') x y → y.val = x.val + c ∧ d ∣ c + 1 + x.val :=
    fun k k' hk hk' x y xy ne =>
      upper k k' hk hk' _ _ x y xy (by rwa [Matrix.sub_apply, sub_ne_zero])
  have agree : ∀ {P M s t : ℕ} {A B : Diagram} {hA : IsConnectedSkew A} {hN : span A = P}
      {hB : IsConnectedSkew B} {hM : span B = M} {q : ℕ} (u : Window hA hN s q)
      (v : Window hB hM t q),
      (∀ x y : Fin q, x ≤ y → ¬(y.val = x.val + c ∧ d ∣ c + 1 + x.val) →
        wK u x y = wK v x y) → CornersOnly u v c d (c + 1) := by
    intro P M s t A B hA hN hB hM q u v H x y xy ne
    by_contra c'
    exact ne (by rw [Matrix.sub_apply, H x y xy c', sub_self])
  have flat : ∀ (k k' : ℕ) (hk : k < m) (hk' : k' < m') (x y : Fin (b - c - 1)), x ≤ y →
      ¬(y.val = x.val + c ∧ d ∣ c + 1 + x.val) → wK (S₀ k hk) x y = wK (S₀' k' hk') x y :=
    fun k k' hk hk' x y xy nc => by
      by_contra c'
      exact nc (corner k k' hk hk' x y xy c')
  have cutsV : ∀ v ∈ V, (∀ k, k < m → IsCut F (k * b + v + c) ∧ IsCut F (k * b + v - 1)) ∧
      ∀ k, k < m' → IsCut F' (k * b + v + c) ∧ IsCut F' (k * b + v - 1) := by
    intro v hv
    obtain ⟨-, k₀, k₀', hk, hk', x, y, hy, rfl, ne⟩ := mem_filter.1 hv
    have dx : d ∣ c + 1 + x.val := (corner k₀ k₀' hk hk' x y (by rw [Fin.le_def]; omega) ne).2
    have edge : ∀ {E : Diagram} {L M : ℕ}, HeadCuts E L b c → L = M * b + c → ∀ k, k < M →
        IsCut E (k * b + c) ∧ IsCut E (k * b + c + (b - c - 1)) := by
      intro E L M H hL k hk
      have le := Nat.mul_le_mul_right b (show k + 1 ≤ M by omega)
      rw [Nat.add_mul, one_mul] at le
      refine ⟨H.after k (by omega), ?_⟩
      have e1 : (k + 1) * b = k * b + b := by rw [Nat.add_mul, one_mul]
      have e2 : k * b + c + (b - c - 1) = (k + 1) * b - 1 := by omega
      rw [e2]
      exact H.before (k + 1) (by omega) (by omega)
    have e0 := edge cuts hlm k₀ hk
    have e0' := edge cuts' hlm' k₀' hk'
    have out : ∀ {E : Diagram} (k : ℕ), IsCut E (k * b + c + x.val) →
        IsCut E (k * b + c + 1 + y.val) →
        IsCut E (k * b + (c + 1 + x.val) + c) ∧ IsCut E (k * b + (c + 1 + x.val) - 1) := by
      intro E k a1 a2
      constructor
      · have e1 : k * b + (c + 1 + x.val) + c = k * b + c + 1 + y.val := by omega
        rw [e1]
        exact a2
      · have e1 : k * b + (c + 1 + x.val) - 1 = k * b + c + x.val := by omega
        rw [e1]
        exact a1
    constructor
    · intro k km
      have ed := edge cuts hlm k km
      have H := corner_cuts (S₀ k₀ hk) (S₀' k₀' hk') U hcd
        (upper k₀ k₀' hk hk' _ _) e0.1 e0.2 e0'.1 e0'.2 hy dx ne (S₀ k km)
        (agree _ _ fun x y xy nc =>
          (flat k₀ k₀' hk hk' x y xy nc).trans (flat k k₀' km hk' x y xy nc).symm)
        (agree _ _ fun x y xy nc => (flat k k₀' km hk' x y xy nc).symm) ed.1 ed.2
      exact out k H.1 H.2
    · intro k km
      have ed := edge cuts' hlm' k km
      have H := corner_cuts (S₀ k₀ hk) (S₀' k₀' hk') U hcd
        (upper k₀ k₀' hk hk' _ _) e0.1 e0.2 e0'.1 e0'.2 hy dx ne (S₀' k km)
        (agree _ _ fun x y xy nc => flat k₀ k hk km x y xy nc)
        (agree _ _ fun x y xy nc =>
          (flat k₀ k₀' hk hk' x y xy nc).symm.trans (flat k₀ k hk km x y xy nc)) ed.1 ed.2
      exact out k H.1 H.2
  have slabs : SlabsAgree (h.board e hreach) (h'.board e hreach') b c := by
    intro j j' x y hj hj' hx hy hxy
    change (j + 1) * b + c ≤ l at hj
    change (j' + 1) * b + c ≤ l' at hj'
    have v := slabWindow cuts h.left h.span_left hcb j hj
    have v' := slabWindow cuts' h'.left h'.span_left hcb j' hj'
    set i : Fin (b - c - 1) := ⟨x - c - 1, by omega⟩ with hi
    set k : Fin (b - c - 1) := ⟨y - c - 1, by omega⟩ with hk
    have H1 := board_ent_window (e := e) (hreach := hreach) v i k
    have H2 := board_ent_window (e := e) (hreach := hreach') v' i k
    have ei : i.val = x - c - 1 := rfl
    have ek : k.val = y - c - 1 := rfl
    rw [show ((j * b + x : ℕ) : ℤ) = ((j * b + c : ℕ) : ℤ) + 1 + i.val by omega,
      show ((j * b + y : ℕ) : ℤ) = ((j * b + c : ℕ) : ℤ) + 1 + k.val by omega,
      show ((j' * b + x : ℕ) : ℤ) = ((j' * b + c : ℕ) : ℤ) + 1 + i.val by omega,
      show ((j' * b + y : ℕ) : ℤ) = ((j' * b + c : ℕ) : ℤ) + 1 + k.val by omega, H1, H2]
    by_contra c'
    have := (upper j j' (complete hj) (complete' hj') v v' i k (by rw [Fin.le_def]; omega)
      (by rwa [Matrix.sub_apply, sub_ne_zero])).1
    omega
  have strips : ∀ t : ℕ, 0 < t → t < b → ∀ x : ℤ, x < b →
      (h.board e hreach).ent x t = (h'.board e hreach').ent x t ∧
      (h.board e hreach).ent ((l : ℤ) - t) ((l : ℤ) - x)
        = (h'.board e hreach').ent ((l' : ℤ) - t) ((l' : ℤ) - x) := by
    intro t t0 tb x xb
    have bl : b + c ≤ l := by
      have := Nat.le_mul_of_pos_left b (show 0 < m by omega)
      omega
    have bl' : b + c ≤ l' := by
      have := Nat.le_mul_of_pos_left b (show 0 < m' by omega)
      omega
    have u : CommonUnits h.left h'.left (b - 1) :=
      ⟨fun k hk => units.left k (by omega), fun k hk => units.right k (by omega)⟩
    have win : ∀ {m : ℕ} {E : Diagram} (hE : IsConnectedSkew E) (hm : span E = m),
        HeadCuts E m b c → b + c ≤ m → Window hE hm 0 (b - 1) := fun hE hm H le =>
      ⟨by omega, sep_zero _ _, by
        rw [Nat.zero_add]
        exact sep_of_isCut _ _ (H.fixed hb le).1⟩
    have v := win h.left h.span_left cuts bl
    have v' := win h'.left h'.span_left cuts' bl'
    have r := win h.rot.left h.rot.span_left (cuts.rotate h.left h.span_left hcb) bl
    have r' := win h'.rot.left h'.rot.span_left (cuts'.rotate h'.left h'.span_left hcb) bl'
    refine ⟨strips_of_masks u v v' (masks v v').1 (masks v v').2 t0 tb xb, ?_⟩
    have H := strips_of_masks (e := e) (hreach := reach_rot hreach) (hreach' := reach_rot hreach')
      (CommonUnits.rotate u) r r' (rmasks r r').1 (rmasks r r').2 t0 tb xb
    rwa [ent_board_rot, ent_board_rot] at H
  -- the family of the interior pairs
  have le1 : ∀ a : Triples m m', a.1.1 < m := fun a => by have := a.2.2.1; omega
  have le2 : ∀ a : Triples m m', a.1.2 < m' := fun a => by have := a.2.2.2.2; omega
  set W : ∀ a : Triples m m', Window h.left h.span_left (a.1.1 * b + c) (b - c - 1) :=
    fun a => S₀ _ (le1 a) with hW
  set W' : ∀ a : Triples m m', Window h'.left h'.span_left (a.1.2 * b + c) (b - c - 1) :=
    fun a => S₀' _ (le2 a) with hW'
  -- every difference of two slabs is a difference of an interior pair
  have interior : ∀ (k k' : ℕ) (hk : k < m) (hk' : k' < m'), ∃ a : Triples m m',
      wK (S₀ k hk) = wK (W a) ∧ wK (S₀' k' hk') = wK (W' a) := by
    intro k k' hk hk'
    obtain ⟨k₁, a1, a2, e1⟩ := placed k hk (S₀ k hk)
    obtain ⟨k₁', a1', a2', e2⟩ := placed' k' hk' (S₀' k' hk')
    exact ⟨⟨(k₁, k₁'), a1, a2, a1', a2'⟩, e1 _, e2 _⟩
  have all : ∀ a : Triples m m', wK (W a) = wK (W' a) ∧ wS (W a) = wS (W' a)
      ∧ wP (W a) = wP (W' a) := by
    intro a
    refine short_slab_of_family (α := Triples m m') (n := b - c - 1) (φ := c + 1)
      (h := fun _ => h) (h' := fun _ => h') (hreach := fun _ => hreach)
      (hreach' := fun _ => hreach') (p := fun a => a.1.1 * b + c)
      (p' := fun a => a.1.2 * b + c) hQ W W' (fun _ => U) c0 hcd hcb hQ.e_lt
      (fun a => upper _ _ (le1 a) (le2 a) _ _) (fun x => ?_) hgrowth
      (fun D lt hD conf => ?_) blank (fun a => ?_) (fun a => ?_) (by omega) le_rfl
      (fun D lt hD conf a₀ i k ik kc _ side ne => ?_) a
    · have := x.2.2
      omega
    all_goals try
      (push_cast
       rw [ZMod.natCast_self, mul_zero, zero_add])
    all_goals
      obtain ⟨dD, Db⟩ := hD.dvd hQ.d_dvd
      have Dpos : 0 < D := Nat.pos_of_dvd_of_pos Db hb
      have cD : c < D := lt_of_lt_of_le hcd (Nat.le_of_dvd Dpos dD)
      -- the step divides every varying residue
      have onD : ∀ v ∈ V, D ∣ v ∧ D ≤ v ∧ v + D ≤ b := by
        intro v hv
        obtain ⟨vb, k₀, k₀', hk, hk', x, y, hy, rfl, ne⟩ := mem_filter.1 hv
        rw [mem_range] at vb
        obtain ⟨a, e1, e2⟩ := interior k₀ k₀' hk hk'
        rw [e1, e2] at ne
        have dv := conf a x y hy (by rwa [Matrix.sub_apply, sub_ne_zero])
        have h1 := Nat.le_of_dvd (by omega) dv
        have h2 := Nat.le_of_dvd (by omega) (Nat.dvd_sub Db dv)
        exact ⟨dv, h1, by omega⟩
    · -- the domains
      have S : ∀ a : Triples m m', SlabDomains h h' hreach hreach' b c D (b - c - 1)
          (a.1.1 * b + c) (a.1.2 * b + c) Q := by
        intro a
        have h1 := a.2.1
        have h2 := a.2.2.1
        have h3 := a.2.2.2.1
        have h4 := a.2.2.2.2
        have m1 := Nat.mul_le_mul_right b h1
        have m2 := Nat.mul_le_mul_right b h2
        have m3 := Nat.mul_le_mul_right b h3
        have m4 := Nat.mul_le_mul_right b h4
        rw [Nat.add_mul] at m2 m4
        have cutF : ∀ k, (k + 1) * b + c ≤ l → ∃ v, D ≤ v ∧ v + D ≤ b ∧
            IsCut F (k * b + v + c) := fun k hk =>
          ⟨v₁, (onD v₁ v1V).2.1, (onD v₁ v1V).2.2, ((cutsV v₁ v1V).1 k (complete hk)).1⟩
        have cutF' : ∀ k, (k + 1) * b + c ≤ l' → ∃ v, D ≤ v ∧ v + D ≤ b ∧
            IsCut F' (k * b + v + c) := fun k hk =>
          ⟨v₁, (onD v₁ v1V).2.1, (onD v₁ v1V).2.2, ((cutsV v₁ v1V).2 k (complete' hk)).1⟩
        exact
          { cuts := cuts
            cuts' := cuts'
            units := units
            reads := reads
            reads' := reads'
            slabs := slabs
            long := fun x r hr => ⟨long_of_slab_cuts cuts hcb lt cutF x r hr,
              long_of_slab_cuts cuts' hcb lt cutF' x r hr⟩
            strips := strips
            low := by omega
            low' := by omega
            room := by omega
            room' := by omega }
      exact ⟨S, fun a => (S a).rot hcb⟩
    · -- off the compared windows
      have h1 := a₀.2.1
      have h2 := a₀.2.2.1
      have h3 := a₀.2.2.2.1
      have h4 := a₀.2.2.2.2
      by_cases common : ∃ q : ℤ, 0 ≤ i - q * b ∧ i - q * b < (b - c - 1 : ℕ) ∧
          0 ≤ k - q * b ∧ k - q * b < (b - c - 1 : ℕ)
      · obtain ⟨q, i2, i3, k2, k3⟩ := common
        have bz : (0 : ℤ) < b := by exact_mod_cast hb
        have q2 : -1 ≤ q ∧ q ≤ 1 := by
          constructor
          · by_contra c'
            have : q * (b : ℤ) ≤ -2 * b := mul_le_mul_of_nonneg_right (by omega) bz.le
            have := hQ.e_lt
            have := Nat.le_of_dvd hb hQ.d_dvd
            rcases side with s1 | s2 <;> omega
          · by_contra c'
            have : 2 * (b : ℤ) ≤ q * b := mul_le_mul_of_nonneg_right (by omega) bz.le
            have := hQ.e_lt
            have := Nat.le_of_dvd hb hQ.d_dvd
            rcases side with s1 | s2 <;> omega
        obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, (k₁ : ℤ) = a₀.1.1 + q :=
          ⟨((a₀.1.1 : ℤ) + q).toNat, by omega⟩
        obtain ⟨k₁', hk₁'⟩ : ∃ k₁ : ℕ, (k₁ : ℤ) = a₀.1.2 + q :=
          ⟨((a₀.1.2 : ℤ) + q).toNat, by omega⟩
        have m1 : k₁ < m := by omega
        have m1' : k₁' < m' := by omega
        obtain ⟨a, e1, e2⟩ := interior k₁ k₁' m1 m1'
        obtain ⟨I, hI⟩ : ∃ I : Fin (b - c - 1), (I.val : ℤ) = i - q * b :=
          ⟨⟨(i - q * b).toNat, by omega⟩, by change (((i - q * b).toNat : ℕ) : ℤ) = _; omega⟩
        obtain ⟨J, hJ⟩ : ∃ J : Fin (b - c - 1), (J.val : ℤ) = k - q * b :=
          ⟨⟨(k - q * b).toNat, by omega⟩, by change (((k - q * b).toNat : ℕ) : ℤ) = _; omega⟩
        refine ⟨a, I, J, q, hI, hJ, ?_⟩
        have shift : ∀ (j j₁ : ℕ) (z : ℤ) (t : Fin (b - c - 1)), (j₁ : ℤ) = j + q →
            (t.val : ℤ) = z - q * b →
            ((j * b + c : ℕ) : ℤ) + 1 + z = ((j₁ * b + c : ℕ) : ℤ) + 1 + t.val := by
          intro j j₁ z t ej et
          push_cast
          rw [ej, et]
          ring
        rw [shift _ _ i I hk₁ hI, shift _ _ k J hk₁ hJ, shift _ _ i I hk₁' hI,
          shift _ _ k J hk₁' hJ, board_ent_window (S₀ k₁ m1), board_ent_window (S₀' k₁' m1'),
          e1, e2]
        rfl
      refine absurd (sub_eq_zero.2 ?_) ne
      obtain ⟨on1, D1, D1'⟩ := onD v₁ v1V
      obtain ⟨on2, D2, D2'⟩ := onD v₂ v2V
      have inrange : ∀ v ∈ V, v₁ ≤ v ∧ v ≤ v₂ := fun v hv =>
        ⟨hv₁ ▸ V.min'_le _ hv, hv₂ ▸ V.le_max' _ hv⟩
      have heD : e < D := lt_of_lt_of_le hQ.e_lt (Nat.le_of_dvd Dpos dD)
      have D2 : 2 * D ≤ b := by
        obtain ⟨z, hz⟩ := Db
        have : 2 ≤ z := by
          by_contra c'
          have : z = 0 ∨ z = 1 := by omega
          rcases this with rfl | rfl <;> omega
        have := Nat.mul_le_mul_left D this
        omega
      rcases side with ⟨i0, i1, row⟩ | ⟨i0, i1, col⟩
      · refine straight_rest (v₁ := v₁) (v₂ := v₂) hcb hlm hlm' m3 m3' cuts cuts' units cD lt
          D1 v12 D2' (fun j hj => ⟨((cutsV v₂ v2V).1 j hj).1, ((cutsV v₁ v1V).1 j hj).2⟩)
          (fun j hj => ⟨((cutsV v₂ v2V).2 j hj).1, ((cutsV v₁ v1V).2 j hj).2⟩)
          (fun k k' hk hk' u u' x y xy nexy => ?_) bounds bounds' heD D2 h1 h2 h3 h4 i0 i1 ik kc
          (fun z => row ?_) common
        · have cy := (corner k k' hk hk' x y xy nexy).1
          have mem := inrange _ (inV k k' hk hk' x y cy nexy)
          exact ⟨cy, mem⟩
        · push_cast at z ⊢
          rw [ZMod.natCast_self]
          linear_combination z
      -- the turned heading
      have lm1 : m - 1 - a₀.1.1 + a₀.1.1 + 1 = m := by omega
      have lm2 : m' - 1 - a₀.1.2 + a₀.1.2 + 1 = m' := by omega
      have low : ∀ {E : Diagram} (hE : IsConnectedSkew E) {L M : ℕ} (hL : span E = L),
          L = M * b + c →
          (∀ j, j < M → IsCut E (j * b + v₂ + c) ∧ IsCut E (j * b + v₁ - 1)) →
          (∀ j, j < M → IsCut E (j * b + v₁ + c) ∧ IsCut E (j * b + v₂ - 1)) →
          ∀ j, j < M → IsCut (SkewGluing.rotate E) (j * b + (b - v₁) + c) ∧
            IsCut (SkewGluing.rotate E) (j * b + (b - v₂) - 1) := by
        intro E hE L M hL hLM lo hi j hj
        have e1 : M * b = j * b + (M - 1 - j) * b + b := by
          have : M = j + (M - 1 - j) + 1 := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mul, Nat.add_mul, one_mul]
        have j2 : M - 1 - j < M := by omega
        have := (onD v₁ v1V).2
        have := (onD v₂ v2V).2
        exact ⟨isCut_rotate hE hL (by omega) (lo _ j2).2,
          isCut_rotate hE hL (by omega) (lo _ j2).1⟩
      have both : ∀ {E : Diagram} {M : ℕ},
          (∀ v ∈ V, ∀ j, j < M → IsCut E (j * b + v + c) ∧ IsCut E (j * b + v - 1)) →
          (∀ j, j < M → IsCut E (j * b + v₂ + c) ∧ IsCut E (j * b + v₁ - 1)) ∧
          (∀ j, j < M → IsCut E (j * b + v₁ + c) ∧ IsCut E (j * b + v₂ - 1)) := fun H =>
        ⟨fun j hj => ⟨(H v₂ v2V j hj).1, (H v₁ v1V j hj).2⟩,
          fun j hj => ⟨(H v₁ v1V j hj).1, (H v₂ v2V j hj).2⟩⟩
      have B := both fun v hv => (cutsV v hv).1
      have B' := both fun v hv => (cutsV v hv).2
      have R := straight_rest (e := e) (h := h.rot) (h' := h'.rot) (hreach := reach_rot hreach)
        (hreach' := reach_rot hreach') (D := D) (v₁ := b - v₂) (v₂ := b - v₁)
        (j := m - 1 - a₀.1.1) (j' := m' - 1 - a₀.1.2)
        (i := ((b - c - 1 : ℕ) : ℤ) - 1 - k) (k := ((b - c - 1 : ℕ) : ℤ) - 1 - i)
        hcb hlm hlm' m3 m3' (cuts.rotate h.left h.span_left hcb)
        (cuts'.rotate h'.left h'.span_left hcb) (CommonUnits.rotate units) cD lt (by omega)
        (by omega) (by omega) (low h.left h.span_left hlm B.1 B.2)
        (low h'.left h'.span_left hlm' B'.1 B'.2)
        (fun k k' hk hk' u u' x y xy nexy => by
          have jk : k + (m - 1 - k) + 1 = m := by omega
          have jk' : k' + (m' - 1 - k') + 1 = m' := by omega
          have r1 := wK_rot_slab (e := e) hlm hcb jk u (S₀ _ (show m - 1 - k < m by omega))
            hreach x y
          have r2 := wK_rot_slab (e := e) hlm' hcb jk' u' (S₀' _ (show m' - 1 - k' < m' by omega))
            hreach' x y
          rw [r1, r2] at nexy
          have := x.isLt
          have := y.isLt
          have xy' := Fin.le_def.1 xy
          have cy := corner (m - 1 - k) (m' - 1 - k') (by omega) (by omega)
            ⟨b - c - 1 - 1 - y.val, by omega⟩ ⟨b - c - 1 - 1 - x.val, by omega⟩ (by
              rw [Fin.le_def]
              change b - c - 1 - 1 - y.val ≤ b - c - 1 - 1 - x.val
              omega) nexy
          have mem := inrange _ (inV (m - 1 - k) (m' - 1 - k') (by omega) (by omega)
            ⟨b - c - 1 - 1 - y.val, by omega⟩ ⟨b - c - 1 - 1 - x.val, by omega⟩ cy.1 nexy)
          have c1 := cy.1
          change b - c - 1 - 1 - x.val = b - c - 1 - 1 - y.val + c at c1
          change v₁ ≤ c + 1 + (b - c - 1 - 1 - y.val) ∧ c + 1 + (b - c - 1 - 1 - y.val) ≤ v₂
            at mem
          exact ⟨by omega, by omega, by omega⟩)
        rbounds rbounds' heD D2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
        (fun z => col (by
          have e1 : ((((b - c - 1 : ℕ) : ℤ) - 1 - k + c + 1 : ℤ)) = (b : ℤ) - 1 - k := by omega
          rw [e1] at z
          push_cast at z ⊢
          rw [ZMod.natCast_self] at z ⊢
          linear_combination -z))
        (fun ⟨q, q1, q2, q3, q4⟩ => common ⟨-q, by
          have e1 : (-q) * (b : ℤ) = -(q * b) := neg_mul _ _
          rw [e1]
          omega⟩)
      have pos : ∀ (L M j₀ : ℕ) (z : ℤ), L = M * b + c → j₀ < M →
          (L : ℤ) - ((((M - 1 - j₀) * b + c : ℕ) : ℤ) + 1 + (((b - c - 1 : ℕ) : ℤ) - 1 - z))
            = ((j₀ * b + c : ℕ) : ℤ) + 1 + z := by
        intro L M j₀ z hL hj
        have e1 : M * b = j₀ * b + (M - 1 - j₀) * b + b := by
          have : M = j₀ + (M - 1 - j₀) + 1 := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mul, Nat.add_mul, one_mul]
        have e2 : (((b - c - 1 : ℕ)) : ℤ) = (b : ℤ) - c - 1 := by omega
        have e3 : (L : ℤ) = ((j₀ * b : ℕ) : ℤ) + (((M - 1 - j₀) * b : ℕ) : ℤ) + b + c := by
          exact_mod_cast (e1 ▸ hL)
        rw [e2, Nat.cast_add, Nat.cast_add]
        linear_combination e3
      rw [ent_board_rot, ent_board_rot,
        pos l m a₀.1.1 i hlm (by omega), pos l m a₀.1.1 k hlm (by omega),
        pos l' m' a₀.1.2 i hlm' (by omega), pos l' m' a₀.1.2 k hlm' (by omega)] at R
      exact R
  obtain ⟨a, e1, e2⟩ := interior j j' hj hj'
  exact e1.trans ((all a).1.trans e2.symm)

/-- **Words of any number of slabs**, through placements: two words whose slabs have the complete
squares of slabs of two words satisfying `lem:short-slab` have equal squares. -/
theorem short_slab_of_placements {p q p' q' r : ℕ} {E E' : Diagram}
    {hE : IsConnectedSkew E} {hE' : IsConnectedSkew E'}
    {hp : span E = p} {hp' : span E' = p'}
    (w : Window hE hp q r) (w' : Window hE' hp' q' r)
    (long : ∀ {j j' : ℕ}, j < m → j' < m' →
      ∀ (v : Window h.left h.span_left (j * b + c) (b - c - 1))
        (v' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)), wK v = wK v')
    (hr : r = b - c - 1)
    (place : ∃ j < m, ∃ v : Window h.left h.span_left (j * b + c) r, wK w = wK v)
    (place' : ∃ j < m', ∃ v : Window h'.left h'.span_left (j * b + c) r, wK w' = wK v) :
    wK w = wK w' := by
  subst hr
  obtain ⟨j, hj, v, e1⟩ := place
  obtain ⟨j', hj', v', e2⟩ := place'
  rw [e1, e2]
  exact long hj hj' v v'

end SkewExistenceAyb.Slab.Three
