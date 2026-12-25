/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.TwinCuts
import SkewExistenceAyb.CutDomains.HeadRanks

/-!
# `lem:two-cuts` with items of any width

By induction on the span over the domains: every head of a domain lies between the last and the
first head of the word, and every slab has the letters of the first slab (`domain_letters`).  A head
or slab that no item of width at least `b + c` passes is read by the ranks on the domain; one inside
a wider item by induction; one inside a leaf (width `b + c`) has, for its heads, the letters of the
two end heads, and for its slab the hypothesis `LeafSlabs`.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' E E' : Diagram} {N b c A C len o i x j v : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
  {k : Coequal D D' len} {kr : ∀ i j, i + j + 0 < len → SkewExistenceAyb.ent k.xM i j = 0}
  {kT : Coequal E E' len} {krT : ∀ i j, i + j + 0 < len → SkewExistenceAyb.ent kT.xM i j = 0}

/-- **The slabs of the leaves**: a block of length `b + c` of the word, opening on the grid, whose
ends are at one height and whose interior is above it, has on the positions `c + 1, …, b - 1` the
letters of the first slab. -/
def LeafSlabs (F : Diagram) (N b c : ℕ) : Prop :=
  ∀ a v : ℕ, 1 ≤ a → b ∣ a → a + (b + c) < N → heightB F (a + (b + c)) = heightB F (a - 1) →
    (∀ k, a ≤ k → k < a + (b + c) → heightB F (a - 1) < heightB F k) → c < v → v < b →
    wordY F (a + v) = wordY F v ∧ wordX F (a + v) = wordX F v

/-- There is no leaf in a word all of whose positions are cuts. -/
theorem leafSlabs_of_cuts {F : Diagram} {N b c : ℕ} (b0 : 0 < b)
    (cuts : ∀ k < N, heightB F k = 1) : LeafSlabs F N b c := by
  intro a _ a1 _ fit _ above _ _
  have h1 := above a le_rfl (by omega)
  rw [cuts (a - 1) (by omega), cuts a (by omega)] at h1
  omega

/-- Heights differ by the same amount in two words with equal letters up to a shift. -/
private theorem height_shift {D F : Diagram} {o len : ℕ}
    (e : ∀ m ≤ len, wordX D m = wordX F (o + m) ∧ wordY D m = wordY F (o + m)) {m m' : ℕ}
    (mm : m ≤ m') (m'l : m' ≤ len) :
    heightB D m' - heightB D m = heightB F (o + m') - heightB F (o + m) := by
  unfold heightB wordHeight
  rw [show m' + 1 = (m + 1) + (m' - m) by omega, show o + m' + 1 = (o + m + 1) + (m' - m) by omega,
    sum_range_add _ (m + 1), sum_range_add _ (o + m + 1)]
  have : ∑ t ∈ range (m' - m), (wordY D (m + 1 + t) - wordX D (m + 1 + t))
      = ∑ t ∈ range (m' - m), (wordY F (o + m + 1 + t) - wordX F (o + m + 1 + t)) :=
    sum_congr rfl fun t ht => by
      rw [mem_range] at ht
      have q := e (m + 1 + t) (by omega)
      rw [q.1, q.2, show o + (m + 1 + t) = o + m + 1 + t by omega]
  rw [this]
  ring

/-! ## The end strips -/

/-- Words with equal potentials below `g` have equal letters below `g`. -/
theorem letters_of_units {A P : Diagram} {g l : ℕ} (hA : IsConnectedSkew A)
    (hP : IsConnectedSkew P) (hAN : span A = N) (hPl : span P = l) (lN : l ≤ N) (gl : g ≤ l)
    (u : ∀ t < g, uA hP t = uA hA t) (m : ℕ) (mg : m < g) :
    wordX P m = wordX A m ∧ wordY P m = wordY A m := by
  obtain ⟨L, gL, -, -, words⟩ := exists_common_prefix hA hP hAN hPl lN gl u
  exact words m (by omega)

/-- **The first and the last head of a domain are those of the word.** -/
theorem sub_ends (cb : c < b) (S : Sub h hreach b c B k kr o) {t : ℕ} (tc : t ≤ c) :
    (wordY D t = wordY F t ∧ wordX D t = wordX F t) ∧
      wordY D (len - t) = wordY F (N - t) ∧ wordX D (len - t) = wordX F (N - t) := by
  have two := S.two
  have fit := S.fit
  have sD : span D = len := k.span_left
  have sF : span F = N := h.span_left
  have low := letters_of_units (N := N) h.left k.left sF sD (by omega) (g := b) (by omega)
    (fun m mb => (S.units.left m mb).symm) t (by omega)
  have high := letters_of_units (N := N) (isConnectedSkew_rotate h.left)
    (isConnectedSkew_rotate k.left) (span_rotate.trans sF) (span_rotate.trans sD) (by omega)
    (g := b) (by omega) (fun m mb => (S.units.right m mb).symm) t (by omega)
  rw [wordX_rotate k.left (by omega), wordX_rotate h.left (by omega),
    wordY_rotate k.left (by omega), wordY_rotate h.left (by omega), sD, sF] at high
  exact ⟨⟨low.2, low.1⟩, high.1, high.2⟩

/-! ## The triangle of a head or slab -/

/-- **An interval of reach below `b` with private endpoints has the entry of its translate**, if no
wide item of the domain contains it. -/
theorem raw_shift (H : CutHeading h hreach b c A C B) (S : Sub h hreach b c B k kr o) {r : ℕ}
    (r0 : 0 < r) (rb : r < b) (x1 : (x : ZMod b) ≠ 0) (x2 : (x : ZMod b) + r ≠ c)
    (fit : x + i * b + r ≤ len)
    (out : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c < w →
      ¬(a ≤ x + i * b ∧ x + i * b + r ≤ a + w))
    (out0 : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c < w →
      ¬(a ≤ x ∧ x + r ≤ a + w)) :
    (k.board 0 kr).ent (x + i * b : ℕ) (x + i * b + r : ℕ) = (k.board 0 kr).ent x (x + r : ℕ) := by
  have x0 : 0 < x := Nat.pos_of_ne_zero fun z => x1 (by rw [z, Nat.cast_zero])
  have one : ∀ p : ℕ, p + r ≤ len →
      (∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c < w →
        ¬(a ≤ p ∧ p + r ≤ a + w)) →
      (k.board 0 kr).ent p (p + r : ℕ) = cv k b c p (p + r : ℕ) := by
    intro p pr n
    refine dboard_eq_cv (by omega) fun p' q' ep eq pq qN => ?_
    refine draw_none pq qN fun a w pos aw long ap qa => n a w pos aw long ⟨by omega, by omega⟩
  rw [one (x + i * b) fit out, one x (by omega) out0]
  have := dcv_shift H S r0 rb (s := (x : ℤ)) (by rwa [Int.cast_natCast])
    (by rwa [Int.cast_natCast]) (by omega) i (by exact_mod_cast (by omega : x + i * b ≤ len))
  rwa [show (x : ℤ) + ((i * b : ℕ) : ℤ) = ((x + i * b : ℕ) : ℤ) by push_cast; ring,
    show ((x + i * b : ℕ) : ℤ) + r = ((x + i * b + r : ℕ) : ℤ) by push_cast; ring,
    show (x : ℤ) + r = ((x + r : ℕ) : ℤ) by push_cast; ring] at this

/-- **A private diagonal entry has the value of its translate**, if no wide item of the domain
contains either position in its interior. -/
theorem raw_diag_shift (H : CutHeading h hreach b c A C B) (S : Sub h hreach b c B k kr o)
    (G : DiagChain h b c D k.left len o) (x1 : (x : ZMod b) ≠ 0) (x2 : (x : ZMod b) ≠ c)
    (fit : x + i * b < len)
    (out : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c < w →
      ¬(a < x + i * b ∧ x + i * b < a + w))
    (out0 : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c < w →
      ¬(a < x ∧ x < a + w)) :
    (k.board 0 kr).ent (x + i * b : ℕ) (x + i * b : ℕ) = (k.board 0 kr).ent x x := by
  have cb := H.cb
  have x0 : 0 < x := Nat.pos_of_ne_zero fun z => x1 (by rw [z, Nat.cast_zero])
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have az : (o : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.offset
  have Fk := S.fit
  have one : ∀ p : ℕ, 0 < p → p < len → (p : ZMod b) = x →
      (∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c < w →
        ¬(a < p ∧ p < a + w)) →
      (k.board 0 kr).ent p p = diagEntry (b + c) F h.left (o + p) := by
    intro p p0 pl pz n
    rw [raw_diag S.facts cb S.two H.least p0 pl (pz.symm ▸ x1) (pz.symm ▸ x2)
      (fun a w pos aw long ap pa => absurd ⟨ap, pa⟩ (n a w pos aw long))]
    exact G p p0 pl (pz.symm ▸ x1) (pz.symm ▸ x2)
  have z : ((x + i * b : ℕ) : ZMod b) = x := by
    rw [Nat.cast_add, Nat.cast_mul, self, mul_zero, add_zero]
  rw [one (x + i * b) (by omega) fit z out, one x x0 (by omega) rfl out0]
  have c1 : ((o + (x + i * b) : ℕ) : ZMod b) = x := by rw [Nat.cast_add, az, zero_add, z]
  have c2 : ((o + x : ℕ) : ZMod b) = x := by rw [Nat.cast_add, az, zero_add]
  exact diag_class H (by rw [c1, c2]) (c1.symm ▸ x1) (c1.symm ▸ x2) (by omega) (by omega)

/-- A wide item of a domain starts on the grid, at least at `b`, and has length `c` mod `b`. -/
private theorem wide_class (cb : c < b) (least : ∀ p, Periodic B p → p = 0)
    (S : Sub h hreach b c B k kr o) {a w : ℕ}
    (pos : IsPositiveItem (wordX D) (wordY D) a (a + w)) (aw : a + w < len) (long : b ≤ w) :
    (∃ q, 0 < q ∧ a = q * b) ∧ (∃ p, w = p * b + c) := by
  have b0 : 0 < b := by omega
  obtain ⟨d, e⟩ := domain_aligned S.facts cb least pos aw long
  have a1 := pos.one_le
  obtain ⟨q, hq⟩ := d
  refine ⟨⟨q, Nat.pos_of_ne_zero fun z => by rw [z, mul_zero] at hq; omega,
    by rw [hq, mul_comm]⟩, w / b, ?_⟩
  have m := (ZMod.natCast_eq_natCast_iff w c b).1 e
  unfold Nat.ModEq at m
  rw [Nat.mod_eq_of_lt cb] at m
  have := Nat.div_add_mod w b
  rw [mul_comm] at this
  omega

/-- Grid arithmetic: a multiple of `b` plus `c` beyond another is beyond it by the next step. -/
private theorem grid_le {p q : ℕ} (cb : c < b) (h : q * b < p * b + c + 1) : q ≤ p := by
  by_contra n
  have := Nat.mul_le_mul_right b (show p + 1 ≤ q by omega)
  rw [Nat.add_mul, one_mul] at this
  omega

/-- **The triangle of the head `i`** for reaches ending before its closing, if no wide item passes
over the whole head. -/
theorem head_interior (H : CutHeading h hreach b c A C B) (S : Sub h hreach b c B k kr o)
    (G : DiagChain h b c D k.left len o) (fit : i * b + c ≤ len)
    (out : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c < w →
      ¬(a ≤ i * b ∧ i * b + c ≤ a + w)) (x0 : 0 < x) (xj : x ≤ j) (jc : j < c) :
    (k.board 0 kr).ent (x + i * b : ℕ) (j + i * b : ℕ) = (k.board 0 kr).ent x j := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have xz : (x : ZMod b) ≠ 0 := zmod_ne_zero_of_lt x0 (by omega)
  have xc : (x : ZMod b) ≠ c := fun e => by
    have := Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff x c b).1 e) (by omega) cb
    omega
  -- a wide item meeting the interior of the head passes over it
  have passes : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c < w →
      a < x + i * b → j + i * b < a + w ∨ (j = x ∧ x + i * b < a + w) → False := by
    intro a w pos aw long ax ja
    obtain ⟨⟨q, -, ea⟩, p, ew⟩ := wide_class cb H.least S pos aw (by omega)
    have e : a + w = (q + p) * b + c := by rw [ea, ew, Nat.add_mul]; omega
    have qi : q ≤ i := by
      by_contra n
      have := Nat.mul_le_mul_right b (show i + 1 ≤ q by omega)
      rw [Nat.add_mul, one_mul] at this
      omega
    have iq : i ≤ q + p := grid_le cb (by omega)
    have := Nat.mul_le_mul_right b qi
    have := Nat.mul_le_mul_right b iq
    exact out a w pos aw long ⟨by omega, by omega⟩
  have none : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c < w →
      a ≤ x → False := fun a w pos aw long ax => by
    obtain ⟨⟨q, q0, ea⟩, -⟩ := wide_class cb H.least S pos aw (by omega)
    have := Nat.le_mul_of_pos_left b q0
    omega
  have start : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c < w →
      a ≠ x + i * b := fun a w pos aw long e => by
    obtain ⟨⟨q, -, ea⟩, -⟩ := wide_class cb H.least S pos aw (by omega)
    refine xz ?_
    have := congrArg (fun n : ℕ => (n : ZMod b)) (e.symm.trans ea)
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] using this
  rcases xj.lt_or_eq with q | q
  · obtain ⟨r, rfl⟩ : ∃ r, j = x + r := ⟨j - x, by omega⟩
    have x2 : (x : ZMod b) + r ≠ c := fun e => by
      rw [← Nat.cast_add] at e
      have := Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff (x + r) c b).1 e)
        (by omega) cb
      omega
    rw [show x + r + i * b = x + i * b + r by omega]
    refine raw_shift H S (by omega) (by omega) xz x2 (by omega) (fun a w pos aw long n => ?_)
      (fun a w pos aw long n => none a w pos aw long n.1)
    rcases n.1.lt_or_eq with p | p
    · rcases (show x + r + i * b ≤ a + w by omega).lt_or_eq with p' | p'
      · exact passes a w pos aw long p (Or.inl p')
      · -- the item ends inside the head, against its length
        obtain ⟨⟨q₁, -, ea⟩, p₁, ew⟩ := wide_class cb H.least S pos aw (by omega)
        have : ((a + w : ℕ) : ZMod b) = c := by
          rw [ea, ew]
          push_cast
          rw [ZMod.natCast_self]
          ring
        rw [← p', show x + r + i * b = x + r + i * b from rfl, Nat.cast_add, Nat.cast_mul,
          ZMod.natCast_self, mul_zero, add_zero, Nat.cast_add] at this
        exact x2 this
    · exact start a w pos aw long p
  · subst j
    refine raw_diag_shift H S G xz xc (by omega) (fun a w pos aw long n => ?_)
      (fun a w pos aw long n => none a w pos aw long n.1.le)
    exact passes a w pos aw long n.1 (Or.inr ⟨rfl, n.2⟩)

/-- **The whole triangle of a head** passed by no item of width at least `b + c`. -/
theorem head_triangle (H : CutHeading h hreach b c A C B) (S : Sub h hreach b c B k kr o)
    (G : DiagChain h b c D k.left len o) (fit : i * b + c + b ≤ len)
    (out : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c ≤ w →
      ¬(a ≤ i * b ∧ i * b + c ≤ a + w)) (x0 : 0 < x) (xj : x ≤ j) (jc : j ≤ c) :
    (k.board 0 kr).ent (x + i * b : ℕ) (j + i * b : ℕ) = (k.board 0 kr).ent x j := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  rcases jc.lt_or_eq with q | q
  · exact head_interior H S G (by omega)
      (fun a w pos aw long => out a w pos aw long.le) x0 xj q
  subst j
  have c0 : 0 < c := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have free : Free D len b c (i * b + c) := by
    intro a w pos aw long q
    obtain ⟨⟨q₁, -, ea⟩, p₁, ew⟩ := wide_class cb H.least S pos aw (by omega)
    have e : a + w = (q₁ + p₁) * b + c := by rw [ea, ew, Nat.add_mul]; omega
    have qi : q₁ ≤ i := grid_le cb (by omega)
    have := Nat.mul_le_mul_right b qi
    exact out a w pos aw long ⟨by omega, q.2⟩
  rw [show c + i * b = i * b + c by omega]
  rcases xj.lt_or_eq with p | p
  · obtain ⟨T, hT⟩ : ∃ T, x + T = c := ⟨c - x, by omega⟩
    have closed := dcv_free_closing H S T (by omega) (by omega) (by omega) i fit free
    unfold ClosedAt at closed
    have one : (k.board 0 kr).ent (x + i * b : ℕ) (i * b + c : ℕ)
        = cv k b c (x + i * b : ℕ) (i * b + c : ℕ) := by
      refine dboard_eq_cv (by omega) fun p' q' ep eq pq qN => ?_
      refine draw_none pq qN fun a w pos aw long ap qa => ?_
      exact free a w pos aw long.le ⟨by omega, by omega⟩
    have two : (k.board 0 kr).ent x c = cv k b c x c := by
      refine dboard_eq_cv (by omega) fun p' q' ep eq pq qN => ?_
      refine draw_none pq qN fun a w pos aw long ap qa => ?_
      obtain ⟨⟨q₁, q0, ea⟩, -⟩ := wide_class cb H.least S pos aw (by omega)
      have := Nat.le_mul_of_pos_left b q0
      omega
    rw [one, two]
    rwa [show ((i * b + c : ℕ) : ℤ) - T = ((x + i * b : ℕ) : ℤ) by push_cast; omega,
      show (c : ℤ) - T = (x : ℤ) by omega] at closed
  · subst x
    rw [show c + i * b = i * b + c by omega]
    exact dclosing_diag H S G c0 fit free

/-! ## The heads and slabs of every domain -/

/-- The letters at `m` of `D` lie between those of the last head of the word at `v` and those of
its first head. -/
private def Between (F : Diagram) (N c : ℕ) (D : Diagram) (m v : ℕ) : Prop :=
  (wordY F (N - c + v) ≤ wordY D m ∧ wordY D m ≤ wordY F v) ∧
    wordX F v ≤ wordX D m ∧ wordX D m ≤ wordX F (N - c + v)

/-- The letters of a connected word are bits, with the caps of a closed word. -/
private theorem bits {P : Diagram} (hP : IsConnectedSkew P) {M : ℕ} (hM : span P = M) :
    (wordY P 0 = 1 ∧ wordX P 0 = 0 ∧ wordY P M = 0 ∧ wordX P M = 1) ∧
      ∀ m ≤ M, (wordX P m = 0 ∨ wordX P m = 1) ∧ (wordY P m = 0 ∨ wordY P m = 1) := by
  have cw := closedWord_wordX_wordY hP
  rw [hM] at cw
  exact ⟨⟨cw.cap_zero.1, cw.cap_zero.2, cw.cap_span.1, cw.cap_span.2⟩,
    fun m mM => cw.binary_le mM⟩

/-- **The last head of the word lies below its first head.** -/
theorem ends_order (H : CutHeading h hreach b c A C B) {v : ℕ} (vc : v ≤ c) :
    wordY F (N - c + v) ≤ wordY F v ∧ wordX F v ≤ wordX F (N - c + v) := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have lc : (N : ZMod b) = c := H.facts.span
  have N2 := H.two
  have sF : span F = N := h.span_left
  have long := H.long
  have N4 : 2 * b + c ≤ N := by split_ifs at long <;> omega
  obtain ⟨caps, bin⟩ := bits h.left sF
  rcases Nat.eq_zero_or_pos v with v0 | v0
  · subst v
    have := bin (N - c + 0) (by omega)
    rw [caps.1, caps.2.1]
    omega
  rcases vc.lt_or_eq with vc' | vc'
  swap
  · subst v
    have := bin c (by omega)
    rw [show N - c + c = N by omega, caps.2.2.1, caps.2.2.2]
    omega
  obtain ⟨M, hM⟩ : b ∣ N - c := by
    refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
    rw [Nat.cast_sub (by omega), lc, sub_self]
  have NM : N = M * b + c := by rw [mul_comm]; omega
  have M2 : 2 ≤ M := by
    refine Nat.le_of_mul_le_mul_right (c := b) ?_ b0
    omega
  have bM : b ≤ M * b := Nat.le_mul_of_pos_left b (by omega)
  have W := Twin.root (hreach := hreach) H
  have none : ∀ a w, IsPositiveItem (wordX F) (wordY F) a (a + w) → a + w < N → b + c ≤ w →
      (∃ q, 0 < q ∧ a = q * b) ∧ a + w + b ≤ N := by
    intro a w pos aw lw
    obtain ⟨⟨q, q0, ea⟩, p, ew⟩ := wide_class cb H.least W.sub pos aw (by omega)
    have e : a + w = (q + p) * b + c := by rw [ea, ew, Nat.add_mul]; omega
    have qp : q + p < M := by
      refine Nat.lt_of_mul_lt_mul_right (a := b) ?_
      omega
    have := Nat.mul_le_mul_right b (show q + p + 1 ≤ M by omega)
    rw [Nat.add_mul (q + p) 1, one_mul] at this
    exact ⟨⟨q, q0, ea⟩, by omega⟩
  have cutc : heightB F c = 1 := by
    have := W.cut_after H (i := 0) (by omega) fun a w pos aw lw q => by
      obtain ⟨⟨q₁, q0, ea⟩, -⟩ := none a w pos aw lw
      have := Nat.le_mul_of_pos_left b q0
      omega
    rwa [zero_mul, zero_add] at this
  have cutd : heightB F (M * b - 1) = 1 :=
    W.cut_before H (i := M) (by omega) (by omega) fun a w pos aw lw q => by
      obtain ⟨⟨q₁, -, ea⟩, fit⟩ := none a w pos aw lw
      omega
  have tri : ∀ x j, 0 < x → x ≤ j → j < c →
      kap h.left h.span_left (x + M * b) (j + M * b) = kap h.left h.span_left x j := by
    intro x j x0 xj jc
    rw [Heading.kap_board (hreach := hreach) (by omega) (by omega),
      Heading.kap_board (hreach := hreach) (by omega) (by omega)]
    refine head_interior H W.sub W.diag (by omega) (fun a w pos aw lw q => ?_) x0 xj jc
    obtain ⟨-, fit⟩ := none a w pos aw lw.le
    omega
  rw [show N - c + v = M * b + v by omega]
  exact last_le_first h.left h.span_left v0 vc' (by omega) (by omega) (by omega) cutc cutd tri

/-- **Every head of a domain lies between the last and the first head of the word, and every slab
has the letters of the first slab**, given `LeafSlabs`. -/
theorem domain_letters (H : CutHeading h hreach b c A C B) (leaf : LeafSlabs F N b c) :
    ∀ len : ℕ, ∀ (D D' E E' : Diagram) (k : Coequal D D' len)
      (kr : ∀ i j, i + j + 0 < len → SkewExistenceAyb.ent k.xM i j = 0) (o : ℕ)
      (kT : Coequal E E' len)
      (krT : ∀ i j, i + j + 0 < len → SkewExistenceAyb.ent kT.xM i j = 0),
      Twin h hreach b c B k kr o kT krT →
      (∀ m ≤ len, wordX D m = wordX F (o + m) ∧ wordY D m = wordY F (o + m)) →
      ∀ M, len = M * b + c →
      (∀ i v, i ≤ M → v ≤ c → Between F N c D (i * b + v) v) ∧
        ∀ i v, i < M → c < v → v < b →
          wordY D (i * b + v) = wordY F v ∧ wordX D (i * b + v) = wordX F v := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  intro len
  induction len using Nat.strong_induction_on with
  | _ len IH =>
    intro D D' E E' k kr o kT krT W word M hM
    have S := W.sub
    have two := S.two
    have fit := S.fit
    have sD : span D = len := k.span_left
    have sF : span F = N := h.span_left
    have lc : (len : ZMod b) = c := S.facts.span
    have M2 : c = 0 ∨ 0 < c := Nat.eq_zero_or_pos c
    have M1 : 0 < M := by
      refine Nat.pos_of_ne_zero fun z => ?_
      rw [z, zero_mul] at hM
      omega
    have bM : b ≤ M * b := Nat.le_mul_of_pos_left b M1
    have NC : c ≤ N := by omega
    have ends := fun t (tc : t ≤ c) => sub_ends (k := k) cb S tc
    have order := fun v (vc : v ≤ c) => ends_order H vc
    -- the first and the last head of the domain are those of the word
    have first : ∀ v ≤ c, Between F N c D (0 * b + v) v := by
      intro v vc
      have e := (ends v vc).1
      have o' := order v vc
      rw [zero_mul, zero_add]
      unfold Between
      rw [e.1, e.2]
      exact ⟨⟨o'.1, le_rfl⟩, le_rfl, o'.2⟩
    have last : ∀ v ≤ c, Between F N c D (M * b + v) v := by
      intro v vc
      have e := (ends (c - v) (by omega)).2
      have o' := order v vc
      rw [show len - (c - v) = M * b + v by omega, show N - (c - v) = N - c + v by omega] at e
      unfold Between
      rw [e.1, e.2]
      exact ⟨⟨le_rfl, o'.1⟩, o'.2, le_rfl⟩
    -- the items of width at least `b + c`
    have big : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c ≤ w →
        ∃ q p, 0 < q ∧ 0 < p ∧ a = q * b ∧ w = p * b + c ∧ q + p < M := by
      intro a w pos aw lw
      obtain ⟨⟨q, q0, ea⟩, p, ew⟩ := wide_class cb H.least S pos aw (by omega)
      have p0 : 0 < p := by
        refine Nat.pos_of_ne_zero fun z => ?_
        rw [z, zero_mul] at ew
        omega
      refine ⟨q, p, q0, p0, ea, ew, Nat.lt_of_mul_lt_mul_right (a := b) ?_⟩
      rw [Nat.add_mul]
      omega
    -- the leaf
    have leafHead : ∀ a, IsPositiveItem (wordX D) (wordY D) a (a + (b + c)) →
        a + (b + c) < len → ∀ v ≤ c,
          Between F N c D (a + v) v ∧ Between F N c D (a + b + v) v := by
      intro a pos aw v vc
      have alD : a + (b + c) < span D := by rw [sD]; exact aw
      obtain ⟨P, hP⟩ := exists_itemWord k.left pos alD
      obtain ⟨⟨q, -, ea⟩, -⟩ := wide_class cb H.least S pos aw (by omega)
      have rr : k.ReachLE 0 := fun i j _ _ ij => kr i j (by omega)
      obtain ⟨P', Mt, -⟩ := k.reach_match_item rr hP pos (by omega)
      have ha : b ∣ a := by rw [ea]; exact dvd_mul_left b q
      have g := leaf_gauges (h := k) (hreach := kr) S.facts H.least cb Mt ha rfl lc
      have U := Offsets.commonUnits_item (g := c + 1) (n := c + 1) Mt.left k.left
        (fun s s0 sc => (g s s0 (by omega)).1) (fun s s0 sc => (g s s0 (by omega)).2) le_rfl
      have sP : span P = b + c := Mt.left.span_eq
      have low : ∀ t ≤ c, wordX P t = wordX F t ∧ wordY P t = wordY F t := fun t tc =>
        letters_of_units (N := N) h.left Mt.left.connected sF sP (by omega) (g := c + 1)
          (by omega) (fun m mc => ((S.units.left m (by omega)).trans (U.left m mc)).symm) t
          (by omega)
      have high : ∀ t ≤ c, wordX P (b + c - t) = wordX F (N - t) ∧
          wordY P (b + c - t) = wordY F (N - t) := by
        intro t tc
        have q' := letters_of_units (N := N) (isConnectedSkew_rotate h.left)
          (isConnectedSkew_rotate Mt.left.connected) (span_rotate.trans sF)
          (span_rotate.trans sP) (by omega) (g := c + 1) (by omega)
          (fun m mc => ((S.units.right m (by omega)).trans (U.right m mc)).symm) t (by omega)
        rw [wordX_rotate Mt.left.connected (by omega), wordX_rotate h.left (by omega),
          wordY_rotate Mt.left.connected (by omega), wordY_rotate h.left (by omega), sP, sF] at q'
        exact ⟨q'.2, q'.1⟩
      have o' := order v vc
      constructor
      · have e := low v vc
        unfold Between
        rw [← hP.wordY_eq v (by omega), ← hP.wordX_eq v (by omega), e.1, e.2]
        exact ⟨⟨o'.1, le_rfl⟩, le_rfl, o'.2⟩
      · have e := high (c - v) (by omega)
        rw [show b + c - (c - v) = b + v by omega, show N - (c - v) = N - c + v by omega] at e
        unfold Between
        rw [show a + b + v = a + (b + v) by omega, ← hP.wordY_eq (b + v) (by omega),
          ← hP.wordX_eq (b + v) (by omega), e.1, e.2]
        exact ⟨⟨le_rfl, o'.1⟩, o'.2, le_rfl⟩
    -- a wider item
    have child : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len →
        b + c < w → ∀ p, w = p * b + c →
        (∀ i v, i ≤ p → v ≤ c → Between F N c D (a + (i * b + v)) v) ∧
          ∀ i v, i < p → c < v → v < b →
            wordY D (a + (i * b + v)) = wordY F v ∧ wordX D (a + (i * b + v)) = wordX F v := by
      intro a w pos aw lw p ew
      obtain ⟨P, P', Q, Q', j, jr, jT, jrT, -, -, W', letters⟩ := W.child H pos aw lw
      have small : w < len := by
        have := pos.one_le
        omega
      have word' : ∀ m ≤ w, wordX P m = wordX F (o + a + m) ∧ wordY P m = wordY F (o + a + m) :=
        fun m mw => by
          rw [(letters m mw).1, (letters m mw).2, show o + a + m = o + (a + m) by omega]
          exact word (a + m) (by omega)
      obtain ⟨heads, slabs⟩ := IH w small P P' Q Q' j jr (o + a) jT jrT W' word' p ew
      have pw : ∀ i, i ≤ p → i * b + c ≤ w := fun i ip => by
        have := Nat.mul_le_mul_right b ip
        omega
      refine ⟨fun i v ip vc => ?_, fun i v ip cv vb => ?_⟩
      · have m := letters (i * b + v) (by have := pw i ip; omega)
        have q := heads i v ip vc
        unfold Between at q ⊢
        rwa [m.1, m.2] at q
      · have le : (i + 1) * b ≤ p * b := Nat.mul_le_mul_right b ip
        rw [Nat.add_mul, one_mul] at le
        have m := letters (i * b + v) (by omega)
        have q := slabs i v ip cv vb
        rwa [m.1, m.2] at q
    -- the cuts
    have cutAfter := fun (i : ℕ) (iM : i < M) => W.cut_after H (i := i) (by
      have := Nat.mul_le_mul_right b (show i + 1 ≤ M by omega)
      rw [Nat.add_mul, one_mul] at this
      omega)
    have cutBefore := fun (i : ℕ) (i0 : 0 < i) (iM : i ≤ M) => W.cut_before H (i := i) i0 (by
      have := Nat.mul_le_mul_right b iM
      omega)
    have cutc : heightB D c = 1 := by
      have := cutAfter 0 M1 fun a w pos aw lw q => by
        obtain ⟨q₁, p, q0, -, ea, -, -⟩ := big a w pos aw lw
        have := Nat.le_mul_of_pos_left b q0
        omega
      rwa [zero_mul, zero_add] at this
    constructor
    · intro i v iM vc
      rcases Nat.eq_zero_or_pos i with i0 | i0
      · rw [i0]
        exact first v vc
      rcases iM.lt_or_eq with iM' | iM'
      swap
      · rw [iM']
        exact last v vc
      by_cases cover : ∃ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) ∧ a + w < len ∧
          b + c ≤ w ∧ a ≤ i * b ∧ i * b + c ≤ a + w
      · obtain ⟨a, w, pos, aw, lw, ai, iw⟩ := cover
        obtain ⟨q, p, q0, p0, ea, ew, qp⟩ := big a w pos aw lw
        have qi : q ≤ i := by
          refine Nat.le_of_mul_le_mul_right (c := b) ?_ b0
          omega
        have iqp : i ≤ q + p := grid_le cb (by rw [Nat.add_mul]; omega)
        have split : i * b = a + (i - q) * b := by
          rw [ea, ← Nat.add_mul, Nat.add_sub_cancel' qi]
        rcases lw.lt_or_eq with wide | short
        · have := (child a w pos aw wide p ew).1 (i - q) v (by omega) vc
          rwa [split, Nat.add_assoc]
        · have p1 : p = 1 := by
            have : p * b = 1 * b := by rw [one_mul]; omega
            exact Nat.eq_of_mul_eq_mul_right b0 this
          have ab : a + (b + c) < len := by omega
          have pos' : IsPositiveItem (wordX D) (wordY D) a (a + (b + c)) := by rwa [short]
          have both := leafHead a pos' ab v vc
          rcases (show i - q = 0 ∨ i - q = 1 by omega) with z | z
          · rw [split, z, zero_mul, add_zero]
            exact both.1
          · rw [split, z, one_mul]
            exact both.2
      -- no item passes over the head: the ranks, on the domain and on its turn
      have out : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c ≤ w →
          ¬(a ≤ i * b ∧ i * b + c ≤ a + w) := fun a w pos aw lw q =>
        cover ⟨a, w, pos, aw, lw, q⟩
      have le1 : (i + 1) * b ≤ M * b := Nat.mul_le_mul_right b iM'
      rw [Nat.add_mul, one_mul] at le1
      have bi : b ≤ i * b := Nat.le_mul_of_pos_left b i0
      have cut1 : heightB D (i * b + c) = 1 := cutAfter i iM' fun a w pos aw lw q => by
        obtain ⟨q₁, p, -, -, ea, ew, -⟩ := big a w pos aw lw
        have qi : q₁ ≤ i := grid_le cb (by omega)
        have := Nat.mul_le_mul_right b qi
        exact out a w pos aw lw ⟨by omega, by omega⟩
      have cut2 : heightB D (i * b - 1) = 1 := cutBefore i i0 iM'.le fun a w pos aw lw q => by
        obtain ⟨q₁, p, -, -, ea, ew, -⟩ := big a w pos aw lw
        have e : a + w = (q₁ + p) * b + c := by rw [ea, ew, Nat.add_mul]; omega
        have qi : q₁ < i := by
          refine Nat.lt_of_mul_lt_mul_right (a := b) ?_
          omega
        have iq : i ≤ q₁ + p := by
          by_contra n
          have := Nat.mul_le_mul_right b (show q₁ + p + 1 ≤ i by omega)
          rw [Nat.add_mul (q₁ + p) 1, one_mul] at this
          omega
        have := Nat.mul_le_mul_right b qi.le
        have := Nat.mul_le_mul_right b iq
        exact out a w pos aw lw ⟨by omega, by omega⟩
      -- the upper bound, from the domain
      have upper : wordY D (i * b + v) ≤ wordY D v ∧ wordX D v ≤ wordX D (i * b + v) := by
        rcases Nat.eq_zero_or_pos v with v0 | v0
        · subst v
          have caps := (bits k.left sD).1
          have m := (bits k.left sD).2 (i * b + 0) (by omega)
          rw [caps.1, caps.2.1]
          omega
        refine head_le_first (c := c) (d := i * b) k.left k.span_left v0 vc (by omega) (by omega)
          (by omega) cutc cut2 cut1 fun x j x0 xj jc => ?_
        rw [Heading.kap_board (hreach := kr) (by omega) (by omega),
          Heading.kap_board (hreach := kr) (by omega) (by omega)]
        exact head_triangle H S W.diag (by omega) out x0 xj jc
      -- the lower bound, from the turned domain
      have lower : wordY D (M * b + v) ≤ wordY D (i * b + v) ∧
          wordX D (i * b + v) ≤ wordX D (M * b + v) := by
        rcases vc.lt_or_eq with vc' | vc'
        swap
        · subst v
          have caps := (bits k.left sD).1
          have m := (bits k.left sD).2 (i * b + c) (by omega)
          rw [show M * b + c = len by omega, caps.2.2.1, caps.2.2.2]
          omega
        have sE : span E = len := kT.span_left
        have srot : span (SkewGluing.rotate D) = len := span_rotate.trans sD
        have heights : ∀ m < len, heightB E m = heightB D (len - 1 - m) := by
          intro m ml
          have same : heightB E m = heightB (SkewGluing.rotate D) m :=
            Cut.heightB_words (n := len) (fun n nl => W.letters n nl) _ (by omega)
          rw [same, Induction.heightB_rotate k.left (by rw [sD]; exact ml), sD]
        have mi : (M - i) * b + i * b = M * b := by
          rw [← Nat.add_mul, Nat.sub_add_cancel iM'.le]
        have mi0 : b ≤ (M - i) * b := Nat.le_mul_of_pos_left b (by omega)
        have ST := W.turn
        have outT : ∀ a w, IsPositiveItem (wordX E) (wordY E) a (a + w) → a + w < len →
            b + c ≤ w → ¬(a ≤ (M - i) * b ∧ (M - i) * b + c ≤ a + w) := by
          intro a w pos aw lw q
          have rot : IsPositiveItem (wordX (SkewGluing.rotate D)) (wordY (SkewGluing.rotate D)) a
              (a + w) := item_of_letters W.letters aw pos
          have Wd : Wide (SkewGluing.rotate D) (b + c - 1) a (a + w) a w :=
            ⟨rot, by rw [srot]; exact aw, by omega, le_rfl, le_rfl⟩
          have W' := Wd.turn (isConnectedSkew_rotate k.left) srot
          have pos' := W'.1
          have aw' := W'.2.1
          rw [SkewGluing.rotate_rotate] at pos' aw'
          rw [sD] at aw'
          have a1 := pos'.one_le
          exact out (len - (a + w)) w pos' aw' lw ⟨by omega, by omega⟩
        have ecut0 : heightB E c = 1 := by
          rw [heights c (by omega), show len - 1 - c = M * b - 1 by omega]
          exact cutBefore M M1 le_rfl fun a w pos aw lw q => by
            obtain ⟨q₁, p, -, -, ea, ew, qp⟩ := big a w pos aw lw
            have := Nat.mul_le_mul_right b (show q₁ + p + 1 ≤ M by omega)
            rw [Nat.add_mul (q₁ + p) 1, one_mul, Nat.add_mul] at this
            omega
        have ecut1 : heightB E ((M - i) * b - 1) = 1 := by
          rw [heights _ (by omega), show len - 1 - ((M - i) * b - 1) = i * b + c by omega]
          exact cut1
        have ecut2 : heightB E ((M - i) * b + c) = 1 := by
          rw [heights _ (by omega), show len - 1 - ((M - i) * b + c) = i * b - 1 by omega]
          exact cut2
        have turned := head_le_first (A := E) (N := len) (c := c) (d := (M - i) * b) (s := c - v)
          kT.left kT.span_left (by omega) (by omega) (by omega) (by omega) (by omega) ecut0 ecut1
          ecut2 fun x j x0 xj jc => by
            rw [Heading.kap_board (hreach := krT) (by omega) (by omega),
              Heading.kap_board (hreach := krT) (by omega) (by omega)]
            exact head_triangle H.turned ST W.diagTurn (by omega) outT x0 xj jc
        have at1 := W.letters ((M - i) * b + (c - v)) (by omega)
        have at2 := W.letters (c - v) (by omega)
        rw [wordX_rotate k.left (by omega), wordY_rotate k.left (by omega), sD] at at1 at2
        rw [at1.1, at1.2, at2.1, at2.2,
          show len - ((M - i) * b + (c - v)) = i * b + v by omega,
          show len - (c - v) = M * b + v by omega] at turned
        exact ⟨turned.2, turned.1⟩
      have f := first v vc
      have la := last v vc
      have df := (ends v vc).1
      have dl := (ends (c - v) (by omega)).2
      rw [show len - (c - v) = M * b + v by omega, show N - (c - v) = N - c + v by omega] at dl
      unfold Between
      rw [df.1, df.2] at upper
      rw [dl.1, dl.2] at lower
      exact ⟨⟨lower.1, upper.1⟩, upper.2, lower.2⟩
    · intro i v iM cv vb
      have le1 : (i + 1) * b ≤ M * b := Nat.mul_le_mul_right b iM
      rw [Nat.add_mul, one_mul] at le1
      -- the first slab is that of the word
      have base : wordY D v = wordY F v ∧ wordX D v = wordX F v := by
        have q := letters_of_units (N := N) h.left k.left sF sD (by omega) (g := b) (by omega)
          (fun m mb => (S.units.left m mb).symm) v vb
        exact ⟨q.2, q.1⟩
      rcases Nat.eq_zero_or_pos i with i0 | i0
      · rw [i0, zero_mul, zero_add]
        exact base
      have bi : b ≤ i * b := Nat.le_mul_of_pos_left b i0
      by_cases cover : ∃ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) ∧ a + w < len ∧
          b + c ≤ w ∧ a ≤ i * b ∧ i * b + b + c ≤ a + w
      · obtain ⟨a, w, pos, aw, lw, ai, iw⟩ := cover
        obtain ⟨q, p, q0, p0, ea, ew, qp⟩ := big a w pos aw lw
        have qi : q ≤ i := by
          refine Nat.le_of_mul_le_mul_right (c := b) ?_ b0
          omega
        have iqp : i + 1 ≤ q + p := grid_le cb (by
          rw [Nat.add_mul, one_mul, Nat.add_mul]
          omega)
        have split : i * b = a + (i - q) * b := by
          rw [ea, ← Nat.add_mul, Nat.add_sub_cancel' qi]
        rcases lw.lt_or_eq with wide | short
        · have := (child a w pos aw wide p ew).2 (i - q) v (by omega) cv vb
          rwa [split, Nat.add_assoc]
        · have p1 : p = 1 := by
            have : p * b = 1 * b := by rw [one_mul]; omega
            exact Nat.eq_of_mul_eq_mul_right b0 this
          have z : i - q = 0 := by omega
          have pos' : IsPositiveItem (wordX D) (wordY D) a (a + (b + c)) := by rwa [short]
          have alen : a + (b + c) < len := by omega
          have az : (o : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.offset
          obtain ⟨⟨q₁, -, ea'⟩, -⟩ := wide_class cb H.least S pos' alen (by omega)
          have a1 := pos'.one_le
          have dvd : b ∣ o + a := Nat.dvd_add S.offset (by rw [ea']; exact dvd_mul_left b q₁)
          have close : heightB F (o + a + (b + c)) = heightB F (o + a - 1) := by
            have t := height_shift word (m := a - 1) (m' := a + (b + c)) (by omega) alen.le
            rw [show heightB D (a + (b + c)) = 1 from pos'.ret, show heightB D (a - 1) = 1 from
                pos'.cut,
              sub_self, show o + (a + (b + c)) = o + a + (b + c) by omega,
              show o + (a - 1) = o + a - 1 by omega] at t
            omega
          have above : ∀ m, o + a ≤ m → m < o + a + (b + c) →
              heightB F (o + a - 1) < heightB F m := by
            intro m m1 m2
            have t := height_shift word (m := a - 1) (m' := m - o) (by omega) (by omega)
            rw [show heightB D (a - 1) = 1 from pos'.cut, show o + (m - o) = m by omega,
              show o + (a - 1) = o + a - 1 by omega] at t
            have u := pos'.above (m - o) (by omega) (by omega)
            change 1 < heightB D (m - o) at u
            omega
          have := leaf (o + a) v (by omega) dvd (by omega) close above cv vb
          have w' := word (a + v) (by omega)
          rw [split, z, zero_mul, add_zero, w'.1, w'.2, show o + (a + v) = o + a + v by omega]
          exact this
      have out : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c ≤ w →
          ¬(a ≤ i * b ∧ i * b + b + c ≤ a + w) := fun a w pos aw lw q =>
        cover ⟨a, w, pos, aw, lw, q⟩
      -- an item passing through the slab passes over the whole of it
      have thru : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c ≤ w →
          a < i * b + b → i * b + c < a + w → False := by
        intro a w pos aw lw ax xa
        obtain ⟨q, p, -, -, ea, ew, -⟩ := big a w pos aw lw
        have e : a + w = (q + p) * b + c := by rw [ea, ew, Nat.add_mul]; omega
        have qi : q ≤ i := by
          by_contra n
          have := Nat.mul_le_mul_right b (show i + 1 ≤ q by omega)
          rw [Nat.add_mul, one_mul] at this
          omega
        have iq : i + 1 ≤ q + p := by
          by_contra n
          have := Nat.mul_le_mul_right b (show q + p ≤ i by omega)
          omega
        have := Nat.mul_le_mul_right b qi
        have := Nat.mul_le_mul_right b iq
        rw [Nat.add_mul i 1, one_mul] at this
        exact out a w pos aw lw ⟨by omega, by omega⟩
      have none : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c ≤ w →
          b ≤ a := fun a w pos aw lw => by
        obtain ⟨q, p, q0, -, ea, -, -⟩ := big a w pos aw lw
        have := Nat.le_mul_of_pos_left b q0
        omega
      have cut0 : heightB D (i * b + c) = 1 := cutAfter i iM fun a w pos aw lw q =>
        thru a w pos aw lw (by omega) q.2
      have cut1 : heightB D (i * b + b - 1) = 1 := by
        have e : (i + 1) * b = i * b + b := by rw [Nat.add_mul, one_mul]
        have := cutBefore (i + 1) (Nat.succ_pos _) iM fun a w pos aw lw q =>
          thru a w pos aw lw (by omega) (by omega)
        rwa [e] at this
      have cut2 : heightB D (b - 1) = 1 := by
        have := cutBefore 1 Nat.one_pos M1 fun a w pos aw lw q => by
          have := none a w pos aw lw
          omega
        rwa [one_mul] at this
      have tri : ∀ x j, c < x → x ≤ j → j < b →
          kap k.left k.span_left (x + i * b) (j + i * b) = kap k.left k.span_left x j := by
        intro x j cx xj jb
        rw [Heading.kap_board (hreach := kr) (by omega) (by omega),
          Heading.kap_board (hreach := kr) (by omega) (by omega)]
        have xz : (x : ZMod b) ≠ 0 := zmod_ne_zero_of_lt (by omega) (by omega)
        have priv : ∀ y, c < y → y < b → (y : ZMod b) ≠ c := fun y cy yb e => by
          have := Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff y c b).1 e) yb cb
          omega
        rcases xj.lt_or_eq with q | q
        · obtain ⟨r, rfl⟩ : ∃ r, j = x + r := ⟨j - x, by omega⟩
          have x2 : (x : ZMod b) + r ≠ c := by
            rw [← Nat.cast_add]
            exact priv _ (by omega) jb
          rw [show x + r + i * b = x + i * b + r by omega]
          refine raw_shift H S (by omega) (by omega) xz x2 (by omega)
            (fun a w pos aw lw n => thru a w pos aw lw.le (by omega) (by omega))
            (fun a w pos aw lw n => ?_)
          have := none a w pos aw lw.le
          omega
        · subst j
          refine raw_diag_shift H S W.diag xz (priv x cx jb) (by omega)
            (fun a w pos aw lw n => thru a w pos aw lw.le (by omega) (by omega))
            (fun a w pos aw lw n => ?_)
          have := none a w pos aw lw.le
          omega
      have q := slab_letters (b := b) (c := c) (d := i * b) k.left k.span_left cv vb bi (by omega)
        (by
          have := cutAfter 0 M1 fun a w pos aw lw q => by
            have := none a w pos aw lw
            omega
          rwa [zero_mul, zero_add] at this)
        cut0 cut1 cut2 tri
      rw [q.1, q.2]
      exact base

/-- **`lem:two-cuts`**, with items of any width, given `LeafSlabs`: the first word has a proper
chart of period `b`. -/
theorem two_cuts (H : CutHeading h hreach b c A C B) (B0 : B ≠ 0)
    (leaf : LeafSlabs F N b c) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have lc : (N : ZMod b) = c := H.facts.span
  have long := H.long
  have N4 : 2 * b + c ≤ N := by split_ifs at long <;> omega
  have b2 : 2 ≤ b := by
    by_contra n
    have b1 : b = 1 := by omega
    subst b1
    refine B0 (funext fun z => ?_)
    have o := H.facts.odd z
    rw [show (c : ZMod 1) - z = z from Subsingleton.elim _ _] at o
    have : (2 : HField) * B z = 0 := by linear_combination o
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  obtain ⟨M, hM⟩ : b ∣ N - c := by
    refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
    rw [Nat.cast_sub (by omega), lc, sub_self]
  have NM : N = M * b + c := by rw [mul_comm]; omega
  have M2 : 2 ≤ M := by
    refine Nat.le_of_mul_le_mul_right (c := b) ?_ b0
    omega
  have bM : b ≤ M * b := Nat.le_mul_of_pos_left b (by omega)
  have W := Twin.root (hreach := hreach) H
  obtain ⟨heads, slabs⟩ := domain_letters H leaf N F G _ _ h hreach 0 h.rot (reach_rot hreach) W
    (fun m _ => by rw [Nat.zero_add]; exact ⟨rfl, rfl⟩) M NM
  have items : ∀ a w, IsPositiveItem (wordX F) (wordY F) a (a + w) → a + w < N → b + c ≤ w →
      b ≤ a ∧ a + w + b ≤ N := by
    intro a w pos aw lw
    obtain ⟨⟨q, q0, ea⟩, p, ew⟩ := wide_class cb H.least W.sub pos aw (by omega)
    have e : a + w = (q + p) * b + c := by rw [ea, ew, Nat.add_mul]; omega
    have qp : q + p < M := by
      refine Nat.lt_of_mul_lt_mul_right (a := b) ?_
      omega
    have := Nat.mul_le_mul_right b (show q + p + 1 ≤ M by omega)
    rw [Nat.add_mul (q + p) 1, one_mul] at this
    have := Nat.le_mul_of_pos_left b q0
    omega
  have cut0 : heightB F c = 1 := by
    have := W.cut_after H (i := 0) (by omega) fun a w pos aw lw q => by
      have := items a w pos aw lw
      omega
    rwa [zero_mul, zero_add] at this
  have cutL : heightB F (M * b - 1) = 1 :=
    W.cut_before H (i := M) (by omega) (by omega) fun a w pos aw lw q => by
      have := items a w pos aw lw
      omega
  have last : ∀ v, N - c + v = M * b + v := fun v => by omega
  refine chart_of_letters (Λ := M) h.left h.span_left b2 cb NM M2 cut0 cutL
    (fun i v _ iM vc => ?_) (fun i v _ iM vc => ?_) (fun i v iM cv vb => slabs i v iM cv vb)
  · have q := heads i v iM.le vc
    exact ⟨q.1.2, q.2.1⟩
  · have q := heads i v iM.le vc
    unfold Between at q
    rw [last v] at q
    exact ⟨q.1.1, q.2.2⟩

end SkewExistenceAyb.CutDomains
