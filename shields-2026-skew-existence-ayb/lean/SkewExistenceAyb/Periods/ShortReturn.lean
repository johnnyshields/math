/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.NaturalWindow
import SkewExistenceAyb.Cases.ActiveSolve

/-!
# The actual short-return entrances

`lem:short-return` uses the direct comparison on the true lag layer. For `t = b` it supplies
one natural window; for `t > b` the two center readings of `lem:narrow-reference` are separate
inputs. When the earlier maximum has grid part zero, the low substitution preserves the whole
physical upper triangle, and `eq:cell-last` applies at the free earlier contacts.
-/

namespace SkewExistenceAyb.ShortReturn

open Finset PowerSeries SkewGluing SkewRestorationClock.Words Caps CellComp CellsSec
open SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.LagMarker LastColumn

variable {F G : Diagram} {N t b c : ℕ} {h : Coequal F G N} {φ : PowerSeries HField}

/-- The data of the short direct layer before any marker tests, at its true first site `t`. -/
structure DirectLayer (h : Coequal F G N) (t b c : ℕ) (φ : PowerSeries HField) : Prop where
  zero : constantCoeff φ = 0
  one : coeff 1 φ = 1
  fit : t ≤ N - c
  narrow : c < b
  pitch : b ∣ t
  low : ∀ i < t, uA h.left i = uA h.right i
  lag : uA h.left t ≠ uA h.right t
  below : VanishesBelow (ent h.xM) N (N - c)
  contact : ent h.xM t (N - c - t) ≠ 0
  first : ∀ i < t, ent h.xM i (N - c - i) = 0
  grid : ∀ i j, i + j = N - c → ent h.xM i j ≠ 0 → b ∣ i ∧ b ∣ j
  cost : ∀ i j, i ≤ N → j ≤ N → N - c < i + j → i + j < N - c + b →
    substXY φ (ent h.xM) i j = 0

private theorem DirectLayer.pos (Y : DirectLayer h t b c φ) : 0 < t := by
  by_contra ht
  have z : t = 0 := by omega
  apply Y.lag
  rw [z, uA_zero, uA_zero]

private theorem DirectLayer.room (Y : DirectLayer h t b c φ) : 2 * t + c < N := by
  have fit := Y.fit
  have cN : c ≤ N := by have := Y.pos; omega
  have room : t < N - c - t := by
    by_contra no
    rcases lt_or_eq_of_le (not_lt.mp no) with lt | eq
    · have e := Y.first (N - c - t) lt
      rw [show N - c - (N - c - t) = t by omega, h.ent_skew, neg_eq_zero] at e
      exact Y.contact e
    · have a := h.ent_skew t t
      have z : (2 : HField) * ent h.xM t t = 0 := by linear_combination a
      exact Y.contact (by rw [eq]; exact (mul_eq_zero.mp z).resolve_left two_ne_zero)
  omega

private theorem DirectLayer.below_subst (Y : DirectLayer h t b c φ) {i j : ℕ}
    (lt : i + j < N - c) : substXY φ (ent h.xM) i j = 0 := by
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
  rw [mem_range] at hp hq
  rw [Y.below p q (by omega) (by omega) (by omega), mul_zero]

private theorem DirectLayer.diag (Y : DirectLayer h t b c φ) {i j : ℕ}
    (eq : i + j = N - c) : substXY φ (ent h.xM) i j = ent h.xM i j := by
  unfold substXY
  rw [sum_eq_single i, sum_eq_single j]
  · rw [powC_self Y.zero Y.one, powC_self Y.zero Y.one, one_mul, one_mul]
  · intro q hq neq
    rw [mem_range] at hq
    rw [Y.below i q (by omega) (by omega) (by omega), mul_zero]
  · simp
  · intro p hp neq
    rw [mem_range] at hp
    refine sum_eq_zero fun q hq => ?_
    rw [mem_range] at hq
    rw [Y.below p q (by omega) (by omega) (by omega), mul_zero]
  · simp

private theorem DirectLayer.grid_subst (Y : DirectLayer h t b c φ) {i j : ℕ}
    (iN : i ≤ N) (jN : j ≤ N) (deg : i + j < N - c + b)
    (nz : substXY φ (ent h.xM) i j ≠ 0) : b ∣ i ∧ b ∣ j := by
  rcases lt_trichotomy (i + j) (N - c) with lt | eq | gt
  · exact False.elim (nz (Y.below_subst lt))
  · exact Y.grid i j eq (Y.diag eq ▸ nz)
  · exact False.elim (nz (Y.cost i j iN jN gt deg))

private theorem DirectLayer.contact_subst (Y : DirectLayer h t b c φ) :
    substXY φ (ent h.xM) t (N - (t + c)) ≠ 0 := by
  have hr := Y.room
  rw [Y.diag (by omega), show N - (t + c) = N - c - t by omega]
  exact Y.contact

/-- The `t = b` entrance of `lem:short-return`. The short layer is a real coequal comparison:
its two support halves enforce the strict half bound, and the united marker tests construct
both actual post copies and the before-`2b` cuts. -/
theorem window_at_pitch (W : WindowData) (Y : DirectLayer W.pair W.b W.b W.ρ φ) :
    W.Conclusion ∧ ∀ A, W.IsHeading A → NaturalSlabs A W.N W.b W.ρ := by
  have L : NaturalLag W.pair W.b W.ρ φ :=
    NaturalLag.of_short_layer Y.low Y.lag Y.contact_subst
      (fun _ _ ht => Y.below_subst ht) (fun i j eq nz => Y.grid i j eq (Y.diag eq ▸ nz)) Y.cost
  exact natural_window W L Y.room Y.zero Y.one

private theorem DirectLayer.caps_and_tests (Y : DirectLayer h t b c φ) :
    (∃ E : EndData F G N t c,
      (∀ j, 0 < j → j < b → ent E.pair.xM t (N - (t + c) + j) = 0) ∧
      (∀ i, 0 < i → i ≤ c → ent E.pair.xM (t + i) (N - (t + c)) = 0)) ∧
    (∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0) := by
  have hroom := Y.room
  have hb0 : 0 < b := by have := Y.narrow; omega
  have ht0 := Y.pos
  have hbt : b ≤ t := Nat.le_of_dvd ht0 Y.pitch
  have hc := Y.narrow
  have bq : b ∣ N - (t + c) :=
    (Y.grid t (N - (t + c)) (by omega)
      (by simpa only [show N - (t + c) = N - c - t by omega] using Y.contact)).2
  have private_offset : ∀ z, b ∣ z → ∀ j, 0 < j → j < b → ¬ b ∣ z + j :=
    fun z bz j j0 jb d => (not_le_of_gt jb) (Nat.le_of_dvd j0 ((Nat.dvd_add_right bz).1 d))
  have offX : ∀ i, t < i → i ≤ t + (b - 1) → ¬ b ∣ i := fun i hi hi' => by
    rw [show i = t + (i - t) by omega]; exact private_offset t Y.pitch _ (by omega) (by omega)
  have vis : ∀ i j, t < i → i ≤ t + max c (b - 1) → i ≤ j → j ≤ N →
      substXY φ (ent h.xM) i (N - j) = 0 := by
    rw [max_eq_right (by omega : c ≤ b - 1)]
    intro i j ti ib ij jN
    by_contra nz
    exact offX i ti ib (Y.grid_subst (by omega) (by omega) (by omega) nz).1
  have last : ∀ j < N - (t + c), substXY φ (ent h.xM) t j = 0 :=
    fun j jlt => Y.below_subst (by omega)
  have far : ∀ y, t + c < y → y ≤ t + (b - 1) → y + (t + c) ≤ N →
      substXY φ (ent h.xM) (y + t) (N - (y + (t + c))) = 0 := by
    intro y hy hs hn
    by_contra nz
    exact offX y (by omega) hs ((Nat.dvd_add_left Y.pitch).1
      (Y.grid_subst (by omega) (by omega) (by omega) nz).1)
  have v : ∀ j, 0 < j → j ≤ b - 1 → substXY φ (ent h.xM) (t + j) (N - (t + c)) = 0 := by
    intro j j0 jb
    by_contra nz
    exact private_offset t Y.pitch j j0 (by omega)
      (Y.grid_subst (by omega) (by omega) (by omega) nz).1
  have tr : ∀ j, 0 < j → j ≤ b - 1 → substXY φ (ent h.xM) t (N - (t + c) + j) = 0 := by
    intro j j0 jb
    by_contra nz
    exact private_offset _ bq j j0 (by omega)
      (Y.grid_subst (by omega) (by omega) (by omega) nz).2
  obtain ⟨E, -⟩ := head_of_subst h ht0 (m := t + c) (by omega) (by omega) Y.low Y.lag Y.zero Y.one
    (fun i j a d e f => vis i j a (by omega) e f) Y.contact_subst last
  obtain ⟨flat, rows⟩ := lag_marker_tests_subst h ht0 (J₀ := c) (s := b - 1) (by omega)
    (by omega) Y.low Y.lag Y.zero Y.one vis Y.contact_subst last far v tr
  exact ⟨⟨by simpa using E, fun j j0 jb => (rows j j0 (by omega)).1,
    fun i i0 ic => (rows i i0 (by omega)).2.1 _ (by omega)⟩, fun k k2 kb => flat k k2 (by omega)⟩

/-- Both actual marker tests on the short direct layer clear the common change below `b`. -/
theorem DirectLayer.flat (Y : DirectLayer h t b c φ) :
    ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0 := Y.caps_and_tests.2

/-- The head bounds at the single-period reference are literal: the union is the initial mask,
the intersection is the terminal mask, and the two omissions are distinct. The middle heads
and the two neighboring slabs here belong to the actual direct pair. -/
theorem DirectLayer.head_reference (Y : DirectLayer h b b c φ) :
    labels F b c ∪ labels G b c = labels F 0 c ∧
      labels F b c ∩ labels G b c = labels F (N - c) c ∧
      (labels F 0 c \ labels F (N - c) c).card = 2 ∧
      (labels F 0 c \ labels F b c).card = 1 ∧ (labels F 0 c \ labels G b c).card = 1 := by
  obtain ⟨⟨E, trans, resp⟩, -⟩ := Y.caps_and_tests
  obtain ⟨union, inter, -, -⟩ := heads_union_inter E Y.narrow le_rfl trans resp
  have cnt := (CellComp.head_counts E union).1
  have hroom := Y.room
  have bp := Y.pos
  have mF := card_head E.pair.left (p := b) (c := c) (by omega)
    (by rw [h.span_left]; omega) E.heads.cut_beforeF E.heads.cut_afterF
  have mG := card_head E.pair.right (p := b) (c := c) (by omega)
    (by rw [h.span_right]; omega) E.heads.cut_beforeG E.heads.cut_afterG
  have cU := card_union_add_card_inter (labels F b c) (labels G b c)
  rw [union] at cU
  have f : labels F b c ⊆ labels F 0 c := union ▸ subset_union_left
  have g : labels G b c ⊆ labels F 0 c := union ▸ subset_union_right
  have fg : labels F (N - c) c ⊆ labels F 0 c := inter ▸ inter_subset_left.trans f
  have rf := card_sdiff_add_card_eq_card f
  have rg := card_sdiff_add_card_eq_card g
  have rfg := card_sdiff_add_card_eq_card fg
  rw [inter] at cU cnt
  exact ⟨union, inter, by omega, by omega, by omega⟩

/-- The cap-local inputs of the two alternatives of `lem:center-reading` used by
`lem:narrow-reference`. These are not hypotheses for the one-period branch. -/
structure LongCenters (F G : Diagram) (N t b c g ε : ℕ) (B : ZMod g → HField)
    (Φ : ℕ → ZMod b → HField) : Prop where
  first : FirstMarkBelow N
  grow : CellComp.Growth g b c ε Φ
  measured : ∀ (P Zs : Diagram) (D : CapData F G P Zs N t c), ¬ IsTranslate P (rotate Zs) →
    CellComp.Measured (cap_input D).1 g b c ε B Φ ∧
      ∀ f, b ∣ f → b < f → 3 * f ≤ span P → CommonTemplate f P (rotate Zs) →
        ∃ lo up : Label → ℕ → ℤ, TwoFree b lo up ∧ Obeys b lo up P ∧ Obeys b lo up (rotate Zs)
  single : ∀ (P Zs : Diagram) (_ : CapData F G P Zs N t c), IsTranslate P (rotate Zs) →
    (∃ (L : Diagram) (χ : Chart), IsConnectedSkew L ∧ span L = 2 * t + c ∧ χ.IsProperLegal ∧
      χ.IsChartOf L ∧ χ.period = t ∧ span χ.ω.E = t + c ∧
        ∀ k ≤ t + c, wordX χ.ω.E k = wordX P k ∧ wordY χ.ω.E k = wordY P k) →
    ∃ lo up : Label → ℕ → ℤ, TwoFree b lo up ∧ Obeys b lo up P

/-- The `t > b` natural reference from the short layer, with the center inputs explicitly paid.
The physical rows and stationary transition then come from `CellComp.narrow_reference`. -/
theorem window_above_pitch (W : WindowData) (Y : DirectLayer W.pair t W.b W.ρ φ) (bt : W.b < t)
    {g ε : ℕ} {B : ZMod g → HField} {Φ : ℕ → ZMod W.b → HField}
    (C : LongCenters W.F W.G W.N t W.b W.ρ g ε B Φ) : W.Conclusion := by
  obtain ⟨⟨E, transverse, response⟩, -⟩ := Y.caps_and_tests
  obtain ⟨k, h⟩ := Y.pitch
  have two : 2 * W.b ≤ t := by
    have kb : 2 ≤ k := by
      by_contra lk
      interval_cases k <;> simp_all
    rw [h, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left W.b kb
  exact (narrow_reference E W.two_le Y.narrow Y.pitch two transverse response C.first C.grow
    C.measured C.single).2

variable {ε L : ℕ} {Φ : ℕ → ℤ → HField}

/-- The live data used in the grid-part-zero part of `lem:short-return` (`m = n = N - c`).
Only the grades through `ε` are used for a retained last column and its two cuts. -/
structure ZeroGridLive (h : Coequal F G N) (φ : PowerSeries HField) (b c ε L : ℕ)
    (Φ : ℕ → ℤ → HField) : Prop where
  below : VanishesBelow (ent h.xM) N (N - c)
  width : ε < c
  pitch : c < b
  grid : b ∣ L
  old : ∀ i j, i ≤ N → j ≤ N → i + j < N - ε →
    substXY φ (ent h.xM) i j ≠ 0 → L ∣ i ∧ L ∣ j
  periodic : ∀ v, Function.Periodic (Φ v) (b : ℤ)
  lists : ∀ i j, 0 < i → i ≤ N → 0 < j → j < N → j ≤ i + ε → i + ε - j < b →
    ¬ b ∣ i → substXY φ (ent h.xM) i (N - j) = Φ (i + ε - j) i
  blank : ∀ v, v < ε → ∀ u : ℤ,
    ((v : ℤ) - ε ≤ u ∧ u ≤ -1) ∨ ((c : ℤ) - ε + v < u ∧ u ≤ c) → Φ v u = 0

/-- The flat change preserves every fitted entry less than `b` orders after the first total,
including the lower entries used to price a gauge at `j > c`. -/
theorem physical_window_entries (below : VanishesBelow (ent h.xM) N (N - c))
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0) {i j : ℕ}
    (iN : i ≤ N) (jN : j ≤ N) (tot : i + j < N - c + b) :
    substXY φ (ent h.xM) i j = ent h.xM i j := by
  have clear : ∀ a k, a < k → k - a < b → powC φ k a = 0 := by
    intro a k ak kc
    have t0 : 0 < k - a := by omega
    have e := Coefficient.powC_near h₀ h₁ t0
      (fun u u2 u' => flat u u2 (by omega)) a (k - a) le_rfl
    rwa [show a + (k - a) = k by omega, ite_eq_right t0.ne', ite_eq_left rfl,
      flat (k - a + 1) (by omega) (by omega), mul_zero, add_zero] at e
  unfold substXY
  rw [sum_eq_single i, sum_eq_single j]
  · rw [powC_self h₀ h₁, powC_self h₀ h₁, one_mul, one_mul]
  · intro q hq ne
    rw [mem_range] at hq
    by_cases close : j - q < b
    · simp [clear q j (by omega) close]
    · rw [below i q (by omega) (by omega) (by omega), mul_zero]
  · simp
  · intro p hp ne
    rw [mem_range] at hp
    refine sum_eq_zero fun q hq => ?_
    rw [mem_range] at hq
    by_cases close : i - p < b
    · simp [clear p i (by omega) close]
    · rw [below p q (by omega) (by omega) (by omega), mul_zero]
  · simp

/-- In particular the flat change preserves the whole upper triangle at grid part zero. -/
theorem physical_triangle (below : VanishesBelow (ent h.xM) N (N - c)) (cN : c ≤ N) (cb : c < b)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0) {i j : ℕ} (tot : i + j ≤ N) :
    substXY φ (ent h.xM) i j = ent h.xM i j :=
  physical_window_entries below h₀ h₁ flat (by omega) (by omega) (by omega)

private theorem ZeroGridLive.old_zero (X : ZeroGridLive h φ b c ε L Φ)
    (Ln : L ∣ N - c) (cL : c < L) {i j : ℕ} (lo : N - c < i + j) (hi : i + j < N - ε) :
    substXY φ (ent h.xM) i j = 0 := by
  by_contra ne
  obtain ⟨iL, jL⟩ := X.old i j (by omega) (by omega) hi ne
  exact (not_le_of_gt (show i + j - (N - c) < L by omega))
    (Nat.le_of_dvd (by omega) (Nat.dvd_sub (dvd_add iL jL) Ln))

private theorem ZeroGridLive.crossings (X : ZeroGridLive h φ b c ε L Φ)
    (Ln : L ∣ N - c) (cL : c < L) (cN : c ≤ N) {x : ℕ} (xb : b ∣ x)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0) :
    ∀ u T, 0 < T → T < c → u + T ≤ N →
      (x ≤ u + T ∧ u < x) ∨ (x + c < u + T ∧ u ≤ x + c) →
      ent h.xM u (N - (u + T)) = 0 := by
  intro u T T0 Tc fit cross
  by_cases axis : u = 0 ∨ u + T = N
  · rcases axis with zu | zj
    · rw [zu, ent_of_lt _ (Nat.succ_pos N) (by omega)]
      exact h.xM_zero_row _
    · rw [zj, Nat.sub_self, ent_column_zero]
  have hsub := physical_triangle X.below (by omega) X.pitch h₀ h₁ flat
    (i := u) (j := N - (u + T)) (by omega)
  rw [← hsub]
  by_cases old : ε < T
  · exact X.old_zero Ln cL (by omega) (by omega)
  have width := X.width
  have gr : u + ε - (u + T) = ε - T := by omega
  have cast : ((ε - T : ℕ) : ℤ) = (ε : ℤ) - T := by rw [Int.ofNat_sub (by omega)]
  have key : ∀ z : ℤ, (u : ℤ) = z + x → Φ (ε - T) u = Φ (ε - T) z := by
    intro z e
    obtain ⟨m, hm⟩ := xb
    rw [e, hm, Nat.cast_mul, mul_comm]
    exact (X.periodic _).int_mul m z
  rcases cross with ⟨left, lt⟩ | ⟨right, le⟩
  · have off : ¬ b ∣ u := fun d => (not_le_of_gt (show x - u < b by have := X.pitch; omega))
      (Nat.le_of_dvd (by omega) (Nat.dvd_sub xb d))
    rw [X.lists u (u + T) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by have := X.pitch; omega) off, gr, key ((u : ℤ) - x) (by omega)]
    exact X.blank _ (by omega) _ (Or.inl (by rw [cast]; omega))
  · have off : ¬ b ∣ u := fun d => (not_le_of_gt (show u - x < b by have := X.pitch; omega))
      (Nat.le_of_dvd (by omega) (Nat.dvd_sub d xb))
    rw [X.lists u (u + T) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by have := X.pitch; omega) off, gr, key ((u : ℤ) - x) (by omega)]
    exact X.blank _ (by omega) _ (Or.inr (by rw [cast]; omega))

private theorem ZeroGridLive.column_period (X : ZeroGridLive h φ b c ε L Φ)
    (Ln : L ∣ N - c) (cL : c < L) {x : ℕ} (xb : b ∣ x) (fit : x + c < N)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0) :
    ∀ j, 1 ≤ j → j ≤ c → ent h.xM (x + j) (N - (x + c)) = ent h.xM j (N - c) := by
  intro j j1 jc
  rw [← physical_triangle X.below (by omega) X.pitch h₀ h₁ flat (by omega),
    ← physical_triangle X.below (by omega) X.pitch h₀ h₁ flat (by omega)]
  by_cases old : j + ε < c
  · rw [X.old_zero Ln cL (by omega) (by omega), X.old_zero Ln cL (by omega) (by omega)]
  have width := X.width
  have pitch := X.pitch
  have off : ¬ b ∣ j := fun d =>
    (not_le_of_gt (show j < b from jc.trans_lt X.pitch)) (Nat.le_of_dvd (by omega) d)
  have off' : ¬ b ∣ x + j := fun d => off ((Nat.dvd_add_right xb).1 d)
  rw [X.lists (x + j) (x + c) (by omega) (by omega) (by omega) fit (by omega)
      (by have := X.pitch; omega) off',
    X.lists j c (by omega) (by omega) (by omega) (by omega) (by omega)
      (by have := X.pitch; omega) off,
    show x + j + ε - (x + c) = j + ε - c by omega]
  obtain ⟨r, hr⟩ := xb
  rw [Nat.cast_add, hr, Nat.cast_mul, mul_comm (b : ℤ), add_comm ((r : ℤ) * b)]
  exact (X.periodic _).int_mul r j

/-- The two actual exponents of an old maximum contact lie on `L`. -/
theorem ZeroGridLive.active_support (X : ZeroGridLive h φ b c ε L Φ) (cN : c ≤ N)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0) {i : ℕ}
    (ne : diagList (ent h.xM) (N - c) i ≠ 0) : L ∣ i ∧ L ∣ (N - c - i) := by
  have width := X.width
  unfold diagList at ne
  split_ifs at ne with hi
  · refine X.old _ _ (by omega) (by omega) (by omega) ?_
    rw [physical_triangle X.below cN X.pitch h₀ h₁ flat (by omega)]
    exact ne
  · contradiction

private theorem active_fit {x : ℕ} (active : diagList (ent h.xM) (N - c) x ≠ 0) :
    x ≤ N - c ∧ 0 < x := by
  refine ⟨?_, ?_⟩
  · by_contra bad
    exact active (by simp [diagList, bad])
  · by_contra bad
    have eq : x = 0 := by omega
    exact active (eq ▸ h.diagList_zero (by omega))

/-- The two cuts and individual retained columns of `eq:cell-last`. -/
structure RetainedContact (h : Coequal F G N) (x c : ℕ) : Prop where
  cuts : IsCut F (x - 1) ∧ IsCut F (x + c) ∧ IsCut G (x - 1) ∧ IsCut G (x + c)
  column : ∀ j, 1 ≤ j → j ≤ c →
    kernelEntry h.left h.span_left (x + j) (x + c) = kernelEntry h.left h.span_left j c ∧
    kernelEntry h.right h.span_right (x + j) (x + c) = kernelEntry h.right h.span_right j c

/-- Grid-part-zero at a free active contact of a live orientation. The actual initial fragments
give the cuts needed to run `eq:cell-last`; the fitted lists give its common column difference. -/
theorem ZeroGridLive.free_contact (X : ZeroGridLive h φ b c ε L Φ) (cN : c ≤ N)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0) (cutF : IsCut F c) (cutG : IsCut G c) {x : ℕ}
    (active : diagList (ent h.xM) (N - c) x ≠ 0)
    (free : ∀ a e, h.Covers x c a e → e - a < L + c) : RetainedContact h x c := by
  have width := X.width
  have support := fun i => X.active_support cN h₀ h₁ flat (i := i)
  obtain ⟨xL, yL⟩ := support x active
  obtain ⟨xm, xpos⟩ := active_fit active
  have Ln : L ∣ N - c := by
    have := dvd_add xL yL
    rwa [show x + (N - c - x) = N - c by omega] at this
  have cL : c < L := X.pitch.trans_le (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos xL xpos) X.grid)
  have C : Coequal.FreeCorner h (N - c) c L x :=
    ⟨by omega, X.below, by omega, cL, fun i nz => (support i nz).1, active, free⟩
  have fit := C.inside.2
  have xb := X.grid.trans xL
  have blank := X.crossings Ln cL cN xb h₀ h₁ flat
  exact ⟨C.cuts blank,
    h.active_column C blank cutF cutG (X.column_period Ln cL xb (by omega) h₀ h₁ flat)⟩

/-- The real short-return consumer at `t = b` and `H = 0`: take the initial cuts from the
proved natural window on `F` and `G*`, and use their live comparison for the free contact. -/
theorem free_contact_at_pitch (W : WindowData) (Y : DirectLayer W.pair W.b W.b W.ρ φ)
    (X : ZeroGridLive W.pair.turn φ W.b W.ρ ε L Φ) {x : ℕ}
    (active : diagList (ent W.pair.turn.xM) (W.N - W.ρ) x ≠ 0)
    (free : ∀ a e, W.pair.turn.Covers x W.ρ a e → e - a < L + W.ρ) :
    RetainedContact W.pair.turn x W.ρ := by
  obtain ⟨-, real⟩ := window_at_pitch W Y
  obtain ⟨-, flat⟩ := Y.caps_and_tests
  have cutF := (real W.F (Or.inl rfl)).cut_initial
  have cutG := (real (rotate W.G) (Or.inr (Or.inr (Or.inr rfl)))).cut_initial
  have hr := Y.room
  exact X.free_contact (by omega) Y.zero Y.one flat cutF cutG active free

/-- A non-free grid-part-zero contact belongs to a strictly shorter matched item.
Widths greater than `c` force matching of a widest covering by the vanishing below the live
leading total. No identification of the two intrinsic inputs is used. -/
theorem matched_cover_of_nonfree (below : VanishesBelow (ent h.xM) N (N - c))
    (cN : c ≤ N) (cL : c < L) {x : ℕ}
    (cover : ∃ a e, h.Covers x c a e ∧ L + c ≤ e - a) :
    ∃ a e, h.Covers x c a e ∧ L + c ≤ e - a ∧ e - a < N ∧
      ∃ P Q, Matched (D := P) (D' := Q) h a (e - a) := by
  classical
  let P : ℕ → Prop := fun k => ∃ a e, h.Covers x c a e ∧ e - a = k
  obtain ⟨a₀, e₀, C, wide⟩ := cover
  have e₀N := C.2.1
  have small : e₀ - a₀ ≤ N := by omega
  let w := Nat.findGreatest P N
  have base : e₀ - a₀ ≤ w := Nat.le_findGreatest small ⟨a₀, e₀, C, rfl⟩
  obtain ⟨a, e, hm, he⟩ := Nat.findGreatest_spec (P := P) small ⟨a₀, e₀, C, rfl⟩
  have upper : ∀ p q, h.Covers x c p q → q - p ≤ e - a := by
    intro p q k
    have qN := k.2.1
    rw [he]
    exact Nat.le_findGreatest (by omega) ⟨p, q, k, rfl⟩
  have wide' : L + c ≤ e - a := by change e₀ - a₀ ≤ Nat.findGreatest P N at base; omega
  obtain ⟨item | item, eN, ax, xe⟩ := hm
  · obtain ⟨-, P, Q, M⟩ := h.matched_of_widest (m := N - c) (H := c) (by omega)
      below item eN (by omega)
      (fun p q I qN pa eq => upper p q ⟨Or.inr I, qN, by omega, by omega⟩)
    exact ⟨a, e, ⟨Or.inl item, eN, ax, xe⟩, wide', by omega, P, Q, M⟩
  · obtain ⟨-, P, Q, M⟩ := h.swap.matched_of_widest (m := N - c) (H := c) (by omega)
      (h.vanish_swap below) item eN (by omega)
      (fun p q I qN pa eq => upper p q ⟨Or.inl I, qN, by omega, by omega⟩)
    exact ⟨a, e, ⟨Or.inr item, eN, ax, xe⟩, wide', by omega, Q, P,
      ⟨M.right, M.left, M.chi_eq.symm⟩⟩

private theorem matched_start_on_grid {P Q : Diagram} {a l x : ℕ}
    (M : Matched (D := P) (D' := Q) h a l) (cN : c ≤ N) (cl : c < l)
    (below : VanishesBelow (ent h.xM) N (N - c))
    (grid : ∀ i, diagList (ent h.xM) (N - c) i ≠ 0 → L ∣ i)
    (ax : a ≤ x) (xl : x + c ≤ a + l) (active : diagList (ent h.xM) (N - c) x ≠ 0) :
    L ∣ a := by
  obtain ⟨ends, inside⟩ := h.active_interior M (m := N - c) (H := c) (by omega) below cl
  rcases eq_or_lt_of_le ax with rfl | ax
  · exact grid _ active
  by_cases eq : x = a + (l - c)
  · rw [eq, ends, neg_ne_zero] at active
    exact grid a active
  have equal := inside (x - a) (by omega) (by omega)
  rw [show a + (x - a) = x by omega] at equal
  have div := Nat.dvd_sub (grid x active) (grid (x - a) (equal ▸ active))
  rwa [show x - (x - a) = a by omega] at div

private theorem rotate_item {A P : Diagram} (hA : IsConnectedSkew A) (sA : span A = N)
    {a l : ℕ} (I : ItemOf A a l P) : ItemOf (rotate A) (N - (a + l)) l (rotate P) := by
  have alN : a + l < N := sA ▸ I.cut_right.1
  have a0 := I.one_le
  have sR : span (rotate A) = N := span_rotate.trans sA
  have left := height_rotate hA (k := N - (a + l) - 1) (by omega)
  have right := height_rotate hA (k := N - (a + l) + l) (by omega)
  rw [show span A - (N - (a + l) - 1) - 1 = a + l by omega] at left
  rw [show span A - (N - (a + l) + l) - 1 = a - 1 by omega] at right
  refine ⟨isConnectedSkew_rotate I.connected, span_rotate.trans I.span_eq, by omega,
    ⟨by omega, left.trans I.cut_right.2⟩, ⟨by omega, right.trans I.cut_left.2⟩,
    fun k kl => ?_, fun k kl => ?_⟩
  · rw [wordX_rotate I.connected (by rw [I.span_eq]; omega),
      wordX_rotate hA (by omega), I.span_eq, I.wordY_eq _ (by omega)]
    congr 1
    omega
  · rw [wordY_rotate I.connected (by rw [I.span_eq]; omega),
      wordY_rotate hA (by omega), I.span_eq, I.wordX_eq _ (by omega)]
    congr 1
    omega

/-- The actual matched covers in the grid-part-zero branch have both margins on `L`. Applying
`eq:active-interior` on the turn is essential when the contact is interior, not an extreme. -/
theorem matched_cover_aligned {P Q : Diagram} {a l x : ℕ}
    (M : Matched (D := P) (D' := Q) h a l) (cN : c ≤ N) (cl : c < l)
    (below : VanishesBelow (ent h.xM) N (N - c))
    (grid : ∀ i, diagList (ent h.xM) (N - c) i ≠ 0 → L ∣ i)
    (ax : a ≤ x) (xl : x + c ≤ a + l) (active : diagList (ent h.xM) (N - c) x ≠ 0) :
    L ∣ a ∧ L ∣ (N - (a + l)) := by
  refine ⟨matched_start_on_grid M cN cl below grid ax xl active, ?_⟩
  have ar : a + l < N := h.span_left ▸ M.left.lt_span
  have xm := (active_fit active).1
  have rot : ∀ i, diagList (ent h.rot.xM) (N - c) i = -diagList (ent h.xM) (N - c) i := by
    intro i
    by_cases fit : i ≤ N - c
    · simp only [diagList, ite_eq_left fit, h.ent_rot]
    · simp only [diagList, ite_eq_right fit, neg_zero]
  have belowR : VanishesBelow (ent h.rot.xM) N (N - c) := fun i j iN jN lt => by
    rw [h.ent_rot, below i j iN jN lt, neg_zero]
  have M' : Matched (D := rotate P) (D' := rotate Q) h.rot (N - (a + l)) l :=
    ⟨rotate_item h.left h.span_left M.left, rotate_item h.right h.span_right M.right, by
      change chi (isConnectedSkew_rotate M.right.connected) =
        chi (isConnectedSkew_rotate M.left.connected)
      exact (chi_rotate M.right.connected).trans
        (M.chi_eq.trans (chi_rotate M.left.connected).symm)⟩
  apply matched_start_on_grid M' cN cl belowR
    (fun i ne => grid i (fun z => ne (by rw [rot, z, neg_zero]))) (x := N - c - x)
    (by omega) (by omega)
  rw [rot, h.diagList_odd xm, neg_neg]
  exact active

/-- Every earlier active contact of the tied short-return either has its two retained columns,
or lies in a wider, strictly shorter, matched item for the length induction. -/
theorem grid_part_zero_contact_at_pitch (W : WindowData) (Y : DirectLayer W.pair W.b W.b W.ρ φ)
    (X : ZeroGridLive W.pair.turn φ W.b W.ρ ε L Φ) {x : ℕ}
    (active : diagList (ent W.pair.turn.xM) (W.N - W.ρ) x ≠ 0) :
    RetainedContact W.pair.turn x W.ρ ∨
      ∃ a e, W.pair.turn.Covers x W.ρ a e ∧ L + W.ρ ≤ e - a ∧ e - a < W.N ∧
        L ∣ a ∧ L ∣ (W.N - e) ∧ L ∣ (e - a - W.ρ) ∧
          ∃ P Q, Matched (D := P) (D' := Q) W.pair.turn a (e - a) := by
  by_cases free : ∀ a e, W.pair.turn.Covers x W.ρ a e → e - a < L + W.ρ
  · exact Or.inl (free_contact_at_pitch W Y X active free)
  · push Not at free
    have hr := Y.room
    obtain ⟨-, flat⟩ := Y.caps_and_tests
    have support := fun i => X.active_support (by omega) Y.zero Y.one flat (i := i)
    obtain ⟨xL, oxL⟩ := support x active
    obtain ⟨xf, xp⟩ := active_fit active
    have hL := Nat.pos_of_dvd_of_pos xL xp
    have nL : L ∣ W.N - W.ρ := by
      simpa only [Nat.sub_add_cancel xf] using dvd_add oxL xL
    obtain ⟨a, e, cover, large, short, P, Q, M⟩ := matched_cover_of_nonfree X.below (by omega)
      (X.pitch.trans_le (Nat.le_of_dvd hL X.grid)) free
    have ae : a ≤ e := by have := cover.2.2.1; have := cover.2.2.2; omega
    obtain ⟨al, er⟩ := matched_cover_aligned M (by omega) (by omega) X.below
      (fun i nz => (support i nz).1) cover.2.2.1 (by have := cover.2.2.2; omega) active
    rw [Nat.add_sub_of_le ae] at er
    have excess : L ∣ (e - a - W.ρ) := by
      have eN := cover.2.1
      rw [show e - a - W.ρ = (W.N - W.ρ) - a - (W.N - e) by omega]
      exact Nat.dvd_sub (Nat.dvd_sub nL al) er
    exact Or.inr ⟨a, e, cover, large, short, al, er, excess, P, Q, M⟩

/-- The positive-width marker instance satisfies the actual short-layer entrance as well.
At `b = 2, c = 1` the open slab is empty. -/
example : ∃ W : WindowData, W.b = 2 ∧ W.ρ = 1 ∧ W.N = 7 ∧
    DirectLayer W.pair W.b W.b W.ρ PowerSeries.X ∧ W.Conclusion := by
  obtain ⟨F, h, low, lag, far, visible, input, last, vertical, transverse⟩ :=
    LagMarker.Witness.data
  have h₀ : constantCoeff (PowerSeries.X : PowerSeries HField) = 0 := constantCoeff_X
  have h₁ : coeff 1 (PowerSeries.X : PowerSeries HField) = 1 := coeff_one_X
  obtain ⟨-, rows⟩ := lag_marker_tests_subst h (D := 2) (J₀ := 1) (s := 1)
    two_pos (by omega) (by omega) low lag h₀ h₁ (by simpa [substXY_X] using visible)
    (by simpa [substXY_X] using input) (by simpa [substXY_X] using last)
    (by simpa [substXY_X] using far) vertical transverse
  have lo : ∀ i j, i < 2 → j ≤ 7 → ent h.xM i j = 0 := fun i j hi hj =>
    Coefficient.rows_below_lag h two_pos low hi (by omega) j hj
  have r3 : ∀ j ≤ 7, ent h.xM 3 j = 0 := (rows 1 one_pos le_rfl).2.1
  have zero : ∀ i j, i + j < 8 → (¬ 2 ∣ i ∨ ¬ 2 ∣ j) → ent h.xM i j = 0 := by
    intro i j deg ng
    by_cases hi : i < 2
    · exact lo i j hi (by omega)
    by_cases hj : j < 2
    · rw [h.ent_skew, lo j i hj (by omega), neg_zero]
    by_cases i3 : i = 3
    · subst i; exact r3 j (by omega)
    by_cases j3 : j = 3
    · subst j; rw [h.ent_skew, r3 i (by omega), neg_zero]
    have eq : (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) := by
      rcases ng with a | a
      · have a' := Nat.dvd_iff_mod_eq_zero.not.mp a
        omega
      · have a' := Nat.dvd_iff_mod_eq_zero.not.mp a
        omega
    rcases eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (rows 1 one_pos le_rfl).1
    · rw [h.ent_skew, (rows 1 one_pos le_rfl).1, neg_zero]
  let W : WindowData := ⟨F, rotate F, 7, 2, 1, h, by decide, by decide, rfl⟩
  have Y : DirectLayer W.pair W.b W.b W.ρ PowerSeries.X := by
    change DirectLayer h 2 2 1 PowerSeries.X
    refine ⟨h₀, h₁, by decide, by decide, dvd_rfl, low, lag, ?_, input,
      fun i hi => lo i (6 - i) hi (by omega), ?_, ?_⟩
    · intro i j iN jN lt
      by_cases even : 2 ∣ i ∧ 2 ∣ j
      · rcases even with ⟨a, d⟩
        have cases : i < 2 ∨ j < 2 ∨ (i = 2 ∧ j = 2) := by omega
        rcases cases with hi | hj | ⟨rfl, rfl⟩
        · exact lo i j hi jN
        · rw [h.ent_skew, lo j i hj iN, neg_zero]
        · exact last _ (by omega)
      · exact zero i j (by omega) (not_and_or.mp even)
    · intro i j eq nz
      simpa only [not_not] using not_or.mp (fun off => nz (zero i j (by omega) off))
    · intro i j _ _ lo' hi'
      rw [substXY_X]
      exact zero i j hi' (by
        by_contra both
        obtain ⟨a, d⟩ := not_or.mp both
        omega)
  exact ⟨W, rfl, rfl, rfl, Y, (window_at_pitch W Y).1⟩

end SkewExistenceAyb.ShortReturn
