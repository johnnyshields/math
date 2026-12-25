/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Columns.DescendingReach

/-!
# The descending comparison on pairs of starts

`lem:two-offsets`.  The individual entries `C T z` of reach `T` at integer starts are compared on
pairs of starts congruent modulo `b`: there is no function of the class.  A nonzero pair at the
class `x` forces a nonzero pair at `x + s`, which is all the level arguments use.

* `Forced`, `Forced.exceptional`: `Columns.PrivateData` for a set of classes instead of a function.
* `compared_pairs`: every reach above `c` is compared at `d` on both headings.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns Finset

variable {d b : ℕ} {K : Type*} [Field K] [CharZero K]

section Forced

variable [NeZero d] {G : Type*} [AddCommGroup G]

/-- `Columns.PrivateData` for the set `S` of classes carrying a nonzero difference: at each of
them the ordered identity holds for some pair, whose own difference is nonzero, and a nonzero
shifted difference puts the shifted class in `S`. -/
structure Forced (B : ZMod d → K) (a k : ZMod d) (π : G →+ ZMod d) (τ : ZMod d → G)
    (S : G → Prop) : Prop where
  lift : ∀ q, π (τ q) = q
  refl : ∀ i, B (a - i) = -B i
  zero : ∀ x, S x → π x ≠ 0 → k - π x ≠ 0 → B (π x) = B (k - π x)
  ident : ∀ x q, S x → π x ≠ 0 → k - π x ≠ 0 → π x + q ≠ 0 →
    ∃ d₁ d₂ : K, d₁ ≠ 0 ∧ (d₂ ≠ 0 → S (x + τ q)) ∧
      (B (π x + q) - B q) * d₁ + (B q - B (k - π x)) * d₂ = 0

/-- A class with two private endpoints and a nonzero difference. -/
def Private (k : ZMod d) (π : G →+ ZMod d) (S : G → Prop) (x : G) : Prop :=
  S x ∧ π x ≠ 0 ∧ k - π x ≠ 0

variable {B : ZMod d → K} {a c k : ZMod d} {π : G →+ ZMod d} {τ : ZMod d → G} {S : G → Prop}

omit [NeZero d] [CharZero K] in
theorem Forced.level_step (h : Forced B a k π τ S) {x : G} (hx : Private k π S x) (q : ZMod d)
    (hq : q = 0 ∨ B q = B (π x)) : π x + q = 0 ∨ B (π x + q) = B (π x) := by
  rcases hq with rfl | hq
  · exact Or.inr (by rw [add_zero])
  by_cases h0 : π x + q = 0
  · exact Or.inl h0
  refine Or.inr ?_
  have h2 := h.zero x hx.1 hx.2.1 hx.2.2
  obtain ⟨d₁, d₂, ne, -, id⟩ := h.ident x q hx.1 hx.2.1 hx.2.2 h0
  rw [← h2, hq, sub_self, zero_mul, add_zero] at id
  exact sub_eq_zero.1 ((mul_eq_zero.1 id).resolve_right ne)

omit [NeZero d] [CharZero K] in
theorem Forced.level_nsmul (h : Forced B a k π τ S) {x : G} (hx : Private k π S x) (n : ℕ)
    (q : ZMod d) (hq : q = 0 ∨ B q = B (π x)) :
    n • π x + q = 0 ∨ B (n • π x + q) = B (π x) := by
  induction n with
  | zero => simpa using hq
  | succ n ih =>
    rw [succ_nsmul', add_assoc]
    exact h.level_step hx _ ih

omit [CharZero K] in
theorem Forced.level_sub (h : Forced B a k π τ S) {x : G} (hx : Private k π S x) (q : ZMod d)
    (hq : π x + q = 0 ∨ B (π x + q) = B (π x)) : q = 0 ∨ B q = B (π x) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have key : (d - 1) • π x + (π x + q) = q := by
    rw [← add_assoc, ← succ_nsmul, Nat.sub_add_cancel hd]
    simp
  have := h.level_nsmul hx (d - 1) _ hq
  rwa [key] at this

omit [CharZero K] in
theorem Forced.level_eq (h : Forced B a k π τ S) {x y : G} (hx : Private k π S x)
    (hy : Private k π S y) : B (π x) = B (π y) := by
  by_contra hne
  have sub : ∀ {w : G}, Private k π S w → ∀ z,
      z ∈ AddSubgroup.zmultiples (π w) → z = 0 ∨ B z = B (π w) := by
    intro w hw z hz
    obtain ⟨n, rfl⟩ := AddSubmonoid.mem_multiples_iff z (π w) |>.1
      ((isOfFinAddOrder_of_finite (π w)).mem_multiples_iff_mem_zmultiples.2 hz)
    simpa using h.level_nsmul hw n 0 (Or.inl rfl)
  have hco : (addOrderOf (π x)).Coprime (addOrderOf (π y)) := by
    refine coprime_addOrderOf_of_disjoint _ _ fun z h1 h2 => ?_
    by_contra hz
    exact hne ((((sub hx z h1).resolve_left hz).symm).trans ((sub hy z h2).resolve_left hz))
  have hxy : B (π x + π y) ≠ B (π y) := by
    intro he
    have := h.level_sub hy (π x) (by rw [add_comm]; exact Or.inr he)
    exact hne (this.resolve_left hx.2.1)
  have hyx : B (π x + π y) ≠ B (π x) := by
    intro he
    have := h.level_sub hx (π y) (Or.inr he)
    exact hne (this.resolve_left hy.2.1).symm
  have hz0 : π x + π y ≠ 0 := by
    intro h0
    have hm : π y ∈ AddSubgroup.zmultiples (π x) := by
      rw [eq_neg_of_add_eq_zero_right h0]
      exact neg_mem (AddSubgroup.mem_zmultiples _)
    exact hne ((sub hx _ hm).resolve_left hy.2.1).symm
  have hzk : k - (π x + π y) ≠ 0 := by
    intro h0
    have : π y = k - π x := by linear_combination (-1 : ZMod d) * h0
    exact hne (by rw [this, ← h.zero x hx.1 hx.2.1 hx.2.2])
  obtain ⟨z, hSz, hπz⟩ : ∃ z, S z ∧ π z = π x + π y := by
    obtain ⟨d₁, d₂, ne, force, id⟩ := h.ident x (π y) hx.1 hx.2.1 hx.2.2 hz0
    refine ⟨x + τ (π y), force fun h0 => ?_, by rw [map_add, h.lift]⟩
    rw [h0, mul_zero, add_zero] at id
    exact ne ((mul_eq_zero.1 id).resolve_left (sub_ne_zero.2 hxy))
  have hz : Private k π S z := ⟨hSz, by rwa [hπz], by rwa [hπz]⟩
  have hgen : π x ∈ AddSubgroup.zmultiples (π x + π y) := by
    obtain ⟨j, hj⟩ := exists_nsmul_eq_self_of_coprime (x := π x) (n := addOrderOf (π y)) hco.symm
    have e : addOrderOf (π y) • π x = addOrderOf (π y) • (π x + π y) := by
      rw [nsmul_add, addOrderOf_nsmul_eq_zero, add_zero]
    have m : j • addOrderOf (π y) • (π x + π y) ∈ AddSubgroup.zmultiples (π x + π y) :=
      AddSubgroup.nsmul_mem _ (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _) _
    rwa [← e, hj] at m
  have := sub hz (π x) (by rwa [hπz])
  rw [hπz] at this
  exact hyx (this.resolve_left hx.2.1).symm

omit [CharZero K] in
theorem Forced.increment_eq_zero (h : Forced B a k π τ S) {x : G} (hx : Private k π S x)
    (q : ZMod d) (hq0 : q ≠ 0) (hqx : q ≠ -π x) : B (π x + q) - B q = 0 := by
  have h0 : π x + q ≠ 0 := fun h0 => hqx (eq_neg_of_add_eq_zero_right h0)
  have second := h.zero x hx.1 hx.2.1 hx.2.2
  rw [sub_eq_zero]
  by_cases hlev : B q = B (π x)
  · rw [hlev]
    exact (h.level_step hx q (Or.inr hlev)).resolve_left h0
  by_contra hΔ
  obtain ⟨d₁, d₂, ne, force, id⟩ := h.ident x q hx.1 hx.2.1 hx.2.2 h0
  rw [← second] at id
  have hS : S (x + τ q) := force fun h1 => by
    rw [h1, mul_zero, add_zero] at id
    exact ne ((mul_eq_zero.1 id).resolve_left (sub_ne_zero.2 hΔ))
  have hk : k - (π x + q) ≠ 0 := by
    intro h1
    have : q = k - π x := by linear_combination (-1 : ZMod d) * h1
    exact hlev (by rw [this, ← second])
  have hπz : π (x + τ q) = π x + q := by rw [map_add, h.lift]
  have hz : Private k π S (x + τ q) := ⟨hS, by rwa [hπz], by rwa [hπz]⟩
  have hβ := h.level_eq hz hx
  rw [hπz] at hβ
  exact hlev ((h.level_sub hx _ (Or.inr hβ)).resolve_left hq0)

/-- With `B` of least period `d` and `B 0 = 0`, no class has two private endpoints and a nonzero
difference. -/
theorem Forced.empty (h : Forced B a k π τ S) (hper : ∀ p, (∀ i, B (p + i) = B i) → p = 0)
    (hB0 : B 0 = 0) (x : G) : ¬Private k π S x := by
  intro hx
  classical
  set X := π x with hX
  have hX0 : X ≠ 0 := hx.2.1
  set Δ : ZMod d → K := fun q => B (X + q) - B q with hΔ
  have van : ∀ q, q ≠ 0 → q ≠ -X → Δ q = 0 := h.increment_eq_zero hx
  have partner : ∀ q, Δ (a - X - q) = Δ q := by
    intro q
    simp only [hΔ]
    have e1 : X + (a - X - q) = a - q := by ring
    have e2 : a - X - q = a - (X + q) := by ring
    rw [e1, e2, h.refl, h.refl]
    ring
  have hsum : Δ 0 + Δ (-X) = 0 := by
    have h1 : ∑ q, Δ q = 0 := by
      simp only [hΔ, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addLeft X) B
    rw [← h1]
    have hne : (0 : ZMod d) ≠ -X := fun e => hX0 (neg_eq_zero.1 e.symm)
    rw [← Finset.sum_pair hne]
    refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    exact van q hq.1 hq.2
  have notper : Δ 0 = 0 → Δ (-X) = 0 → False := by
    intro h0 h1
    refine hX0 (hper X fun i => sub_eq_zero.1 ?_)
    change Δ i = 0
    by_cases hi0 : i = 0
    · rw [hi0, h0]
    by_cases hix : i = -X
    · rw [hix, h1]
    exact van i hi0 hix
  have one : Δ 0 = 0 → False := fun h0 => notper h0 (by rwa [h0, zero_add] at hsum)
  -- `Δ 0 = B X - B 0 = B X`, and `B (-X) = 0 - Δ (-X)`
  have hXa : X = a := by
    by_contra hne
    by_cases ha : a = 0
    · have e : Δ (-X) = Δ 0 := by simpa [ha] using partner 0
      rw [e, ← two_mul] at hsum
      exact one ((mul_eq_zero.1 hsum).resolve_left two_ne_zero)
    refine one ?_
    rw [← partner 0, sub_zero]
    refine van _ (fun e => hne (sub_eq_zero.1 e).symm) fun e => ha ?_
    linear_combination e
  refine one ?_
  have : B a = -B 0 := by simpa using h.refl 0
  simp only [hΔ, add_zero, hXa, this, hB0, neg_zero, sub_zero]

end Forced

/-! ## Pairs of starts -/

/-- The window of starts of reach `T`: a margin `b` at both ends. -/
def InWindow (N b T y : ℕ) : Prop := b ≤ y ∧ y + T + b ≤ N

/-- The fixed entry at the grade `H` of the column, at shift `t - h`: zero when its start is before
the word. -/
def gridFix (C : ℕ → ℕ → K) (T H t : ℕ) : K := if T + H ≤ t then C (T + H) (t - T - H) else 0

/-- `eq:shifted-upper` at reach `T` between two starts of the window congruent modulo `b`, at a
private row.  When the column is on the grid, the value at it of grade `h - c` is not given by the
lists; the identity asks that the difference it multiplies vanishes. -/
def PairIdentAt (F : ℕ → ZMod b → K) (N h c : ℕ) (C : ℕ → ℕ → K) (T : ℕ) : Prop :=
  ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
    ∀ r : ZMod b, (y : ZMod b) + r ≠ 0 →
    ((y : ZMod b) + T = c → ∀ v : ℕ, v = y ∨ v = y' →
      C (T + (h - c)) ((v : ℤ) + shift h r).toNat
        = gridFix C T (h - c) ((h : ℤ) + shift h r).toNat) →
    ∑ u ∈ range b,
      ((F u ((y : ZMod b) + r) - F u (r + u)) * (C (T + u) (y - u) - C (T + u) (y' - u))
        + (F u ((y : ZMod b) + T - h + u) + F u (r + u))
          * (C (T + u) ((y : ℤ) + shift h r).toNat
            - C (T + u) ((y' : ℤ) + shift h r).toNat)) = 0

/-- `PairIdentAt` at every reach above the width. -/
def PairIdent (F : ℕ → ZMod b → K) (N h c : ℕ) (C : ℕ → ℕ → K) : Prop :=
  ∀ T, c < T → PairIdentAt F N h c C T

/-- Every start below `N - c` has the entry of a start of the window in its class. -/
def PairReloc (N b c : ℕ) (C : ℕ → ℕ → K) : Prop :=
  ∀ T, c < T → T ≤ b + c → ∀ z, z + c < N →
    ∃ w, InWindow N b T w ∧ (w : ZMod b) = z ∧ C T w = C T z

/-- The class of a start before the word, `t - T` with `t ≤ b` and `t < T`, contains a start
with no entry of reach `T`. -/
def PairZero (N b c : ℕ) (C : ℕ → ℕ → K) : Prop :=
  ∀ T t, 0 < t → t ≤ b → t < T →
    ∃ z, z + c < N ∧ (z : ZMod b) = (t : ZMod b) - T ∧ C T z = 0

/-- The reach `T` is compared at `d`: two starts of the window congruent modulo `b` have the same
entry, unless the class is on the `d`-grid at both ends. -/
def PairCompared (hdb : d ∣ b) (N c : ℕ) (C : ℕ → ℕ → K) (T : ℕ) : Prop :=
  ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
    ((y : ZMod d) ≠ 0 ∨ (y : ZMod d) + T ≠ c) → C T y = C T y'

/-- Every private start below `N - c` has the entry of reach `T` of a start of the window in its
class. -/
def PrivReloc (N b c : ℕ) (C : ℕ → ℕ → K) (T : ℕ) : Prop :=
  ∀ z, z + c < N → (z : ZMod b) ≠ 0 → ∃ w, InWindow N b T w ∧ (w : ZMod b) = z ∧ C T w = C T z

/-- The reach `T` is compared on all private starts. -/
def PrivCompared (_hdb : d ∣ b) (N c : ℕ) (C : ℕ → ℕ → K) (T : ℕ) : Prop :=
  ∀ z z' : ℕ, z + c < N → z' + c < N → (z : ZMod b) = z' → (z : ZMod b) ≠ 0 →
    ((z : ZMod d) ≠ 0 ∨ (z : ZMod d) + T ≠ c) → C T z = C T z'

variable {hdb : d ∣ b} {B : ZMod d → K} {F : ℕ → ZMod b → K} {N h c : ℕ} {C : ℕ → ℕ → K}

omit [CharZero K] in
/-- Starts of the window of one class agree when their `d`-class satisfies `P`; then so do any
two starts below `N - c` of that class. -/
theorem compared_any (hdb : d ∣ b) (rel : PairReloc N b c C)
    (large : ∀ T z, b + c < T → C T z = 0) {T z z' : ℕ} (cT : c < T) (P : ZMod d → Prop)
    (cmp : ∀ w w' : ℕ, InWindow N b T w → InWindow N b T w' → (w : ZMod b) = w' →
      P (w : ZMod d) → C T w = C T w')
    (hz : z + c < N) (hz' : z' + c < N) (same : (z : ZMod b) = z') (off : P (z : ZMod d)) :
    C T z = C T z' := by
  rcases lt_or_ge (b + c) T with big | small
  · rw [large T z big, large T z' big]
  obtain ⟨w, ww, we, wv⟩ := rel T cT small z hz
  obtain ⟨w', ww', we', wv'⟩ := rel T cT small z' hz'
  have cast : ∀ m : ℕ, ((m : ZMod b).cast : ZMod d) = (m : ZMod d) := fun m =>
    ZMod.cast_natCast hdb m
  have e : (w : ZMod d) = z := by rw [← cast w, we, cast]
  rw [← wv, ← wv']
  exact cmp w w' ww ww' (by rw [we, we', same]) (by rwa [e])

omit [Field K] [CharZero K] in
/-- The two-private comparison of the window carries to all private starts. -/
theorem privTwo_of (hdb : d ∣ b) {T : ℕ} (rel : PrivReloc N b c C T)
    (two : ∀ z z' : ℕ, InWindow N b T z → InWindow N b T z' → (z : ZMod b) = z' →
      (z : ZMod d) ≠ 0 → (z : ZMod d) + T ≠ c → C T z = C T z')
    (z z' : ℕ) (hz : z + c < N) (hz' : z' + c < N) (same : (z : ZMod b) = z')
    (zd : (z : ZMod d) ≠ 0) (ze : (z : ZMod d) + T ≠ c) : C T z = C T z' := by
  have zp : (z : ZMod b) ≠ 0 := fun c' => zd (by
    rw [← map_natCast (ZMod.castHom hdb (ZMod d)) z, c', map_zero])
  obtain ⟨w, ww, we, wv⟩ := rel z hz zp
  obtain ⟨w', ww', we', wv'⟩ := rel z' hz' (by rwa [← same])
  have cast : ∀ m : ℕ, ((m : ZMod b).cast : ZMod d) = (m : ZMod d) := fun m =>
    ZMod.cast_natCast hdb m
  have ed : (w : ZMod d) = z := by rw [← cast w, we, cast]
  rw [← wv, ← wv']
  exact two w w' ww ww' (by rw [we, we', same]) (by rwa [ed]) (by rwa [ed])

omit [CharZero K] in
/-- Above the width the comparison on the window gives the comparison on private starts. -/
theorem privCompared_of (hdb : d ∣ b) (rel : PairReloc N b c C)
    (large : ∀ T z, b + c < T → C T z = 0) {T : ℕ} (cT : c < T)
    (cmp : PairCompared hdb N c C T) : PrivCompared hdb N c C T :=
  fun _ _ hz hz' same _ off => compared_any hdb rel large cT
    (fun v : ZMod d => v ≠ 0 ∨ v + T ≠ c) cmp hz hz' same off

/-- The classes compared at reach `T`: not on the `d`-grid at both ends. -/
def OffGrid (c T : ℕ) (v : ZMod d) : Prop := v ≠ 0 ∨ v + T ≠ c

/-- **Two private endpoints** at one reach, the higher reaches being compared. -/
theorem pairs_two_private [NeZero d] [NeZero b] (L : Lists hdb B F c h) (hb0 : B 0 = 0)
    (cb : c < b) (hb : h < b) (hc : c ≤ h) (large : ∀ T z, b + c < T → C T z = 0) {T : ℕ}
    (T0 : 0 < T) (rel : T ≤ b + c → PrivReloc N b c C T) (ident : PairIdentAt F N h c C T)
    (high : ∀ T', T < T' → PrivCompared hdb N c C T') (y y' : ℕ) (wy : InWindow N b T y)
    (wy' : InWindow N b T y') (same : (y : ZMod b) = y') (py : (y : ZMod d) ≠ 0)
    (pe : (y : ZMod d) + T ≠ c) : C T y = C T y' := by
  have h0 := L.h_pos
  set π : ZMod b →+ ZMod d := (ZMod.castHom hdb (ZMod d)).toAddMonoidHom with hπ
  have πn : ∀ m : ℕ, π (m : ZMod b) = (m : ZMod d) := fun m => by
    change ZMod.castHom hdb (ZMod d) (m : ZMod b) = _
    rw [map_natCast]
  set τ : ZMod d → ZMod b := fun q => (q.val : ZMod b) with hτ
  have lift : ∀ q, π (τ q) = q := fun q => by rw [hτ, πn, ZMod.natCast_zmod_val]
  set S : ZMod b → Prop := fun x => ∃ z z' : ℕ, InWindow N b T z ∧ InWindow N b T z' ∧
    (z : ZMod b) = x ∧ (z' : ZMod b) = x ∧ C T z ≠ C T z' with hS
  -- the identity at a nonzero pair
  have key : ∀ z z' : ℕ, InWindow N b T z → InWindow N b T z' → (z : ZMod b) = z' →
      (z : ZMod d) ≠ 0 → (z : ZMod d) + T ≠ c → ∀ r : ZMod b,
      (z : ZMod d) + π r ≠ 0 →
      (B ((z : ZMod d) + π r) - B (π r)) * (C T z - C T z')
        + (B ((z : ZMod d) + T - h) + B (π r))
          * (C T ((z : ℤ) + shift h r).toNat - C T ((z' : ℤ) + shift h r).toNat) = 0 := by
    intro z z' wz wz' e zd ze r zr
    have castd : ∀ m : ℕ, π (m : ZMod b) = (m : ZMod d) := πn
    have zrb : (z : ZMod b) + r ≠ 0 := fun c' => zr (by
      have := congrArg π c'
      rwa [map_add, πn, map_zero] at this)
    have offb : (z : ZMod b) + T ≠ c := fun c' => ze (by
      have := congrArg π c'
      rwa [map_add, πn, πn, πn] at this)
    have := ident z z' wz wz' e r zrb (fun c' => absurd c' offb)
    rw [Finset.sum_eq_single 0] at this
    · have lead : ∀ v : ZMod b, F 0 v = B (π v) := fun v => L.leading v
      simpa only [lead, Nat.cast_zero, add_zero, Nat.sub_zero, map_add, map_sub, πn] using this
    · intro u ub u0
      have ub' := mem_range.1 ub
      have Tu : T < T + u := by omega
      have wz1 := wz.1
      have wz2 := wz.2
      have wz1' := wz'.1
      have wz2' := wz'.2
      have s1 : -(h : ℤ) < shift h r := by unfold shift; omega
      have s2 : (h : ℤ) + shift h r ≤ b := by
        have := ZMod.val_lt (r + ((h - 1 : ℕ) : ZMod b))
        unfold shift; omega
      set s := shift h r with hs
      have sr : ((s : ℤ) : ZMod b) = r := cast_shift h0 r
      have first : (F u ((z : ZMod b) + r) - F u (r + u))
          * (C (T + u) (z - u) - C (T + u) (z' - u)) = 0 := by
        by_cases zu : (z : ZMod b) = u
        · rw [zu, add_comm, sub_self, zero_mul]
        refine mul_eq_zero_of_right _ (sub_eq_zero.2 (high _ Tu _ _ (by omega) (by omega)
          (by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), e])
          (by rw [Nat.cast_sub (by omega), sub_ne_zero]; exact zu) (Or.inr ?_)))
        rw [Nat.cast_sub (by omega), Nat.cast_add]
        intro c'
        exact ze (by linear_combination c')
      have castI : ∀ v : ℕ, InWindow N b T v →
          ((((v : ℤ) + s).toNat : ℕ) : ZMod b) = (v : ZMod b) + r := by
        intro v wv
        have wv1 := wv.1
        have c' := congrArg (Int.cast : ℤ → ZMod b)
          (Int.toNat_of_nonneg (show (0 : ℤ) ≤ v + s by omega))
        push_cast at c'
        rw [c', sr]
      have second : C (T + u) ((z : ℤ) + s).toNat = C (T + u) ((z' : ℤ) + s).toNat := by
        refine high _ Tu _ _ (by omega) (by omega) (by rw [castI z wz, castI z' wz', e])
          (by rw [castI z wz]; exact zrb) (Or.inl ?_)
        have : ((((z : ℤ) + s).toNat : ℕ) : ZMod d) = (z : ZMod d) + π r := by
          rw [← πn, castI z wz, map_add, πn]
        rwa [this]
      rw [first, second, sub_self, mul_zero, add_zero]
    · intro c'
      exact absurd (mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne b))) c'
  have s0 : shift h (0 : ZMod b) = 0 := by
    simpa using shift_natCast (b := b) (s := 0) h0 (by omega)
  have refl' : ∀ i, B ((c : ZMod d) - h - i) = -B i := L.refl
  have mirror : ∀ x : ZMod d, B (x + T - h) = -B ((c : ZMod d) - T - x) := by
    intro x
    rw [← refl']
    congr 1
    ring
  have forced : Forced B ((c : ZMod d) - h) ((c : ZMod d) - T) π τ S := by
    refine ⟨lift, refl', ?_, ?_⟩
    · rintro x ⟨z, z', wz, wz', zx, z'x, ne⟩ px pxe
      have zd : (z : ZMod d) = π x := by rw [← zx, πn]
      have pz : (z : ZMod d) + T ≠ c := by
        rw [zd]; intro c'; exact pxe (by linear_combination -c')
      have := key z z' wz wz' (by rw [zx, z'x]) (by rwa [zd]) pz 0
        (by rw [map_zero, add_zero, zd]; exact px)
      rw [map_zero, add_zero, s0, add_zero, add_zero, Int.toNat_natCast, Int.toNat_natCast,
        zd, mirror] at this
      have f : (B (π x) - B ((c : ZMod d) - T - π x)) * (C T z - C T z') = 0 := by
        linear_combination this
      exact sub_eq_zero.1 ((mul_eq_zero.1 f).resolve_right (sub_ne_zero.2 ne))
    · rintro x q ⟨z, z', wz, wz', zx, z'x, ne⟩ px pxe pq
      have e_zz : (z : ZMod b) = z' := by rw [zx, z'x]
      have zd : (z : ZMod d) = π x := by rw [← zx, πn]
      have pz : (z : ZMod d) + T ≠ c := by
        rw [zd]; intro c'; exact pxe (by linear_combination -c')
      set r := τ q with hr
      have πr : π r = q := lift q
      set z₁ := ((z : ℤ) + shift h r).toNat with hz₁
      set z₂ := ((z' : ℤ) + shift h r).toNat with hz₂
      refine ⟨C T z - C T z', C T z₁ - C T z₂, sub_ne_zero.2 ne, fun ne2 => ?_, ?_⟩
      swap
      · have := key z z' wz wz' (by rw [zx, z'x]) (by rwa [zd]) pz r (by rwa [zd, πr])
        rw [πr, zd, mirror] at this
        linear_combination this
      have s1 : -(h : ℤ) < shift h r := by unfold shift; omega
      have s2 : (h : ℤ) + shift h r ≤ b := by
        have := ZMod.val_lt (r + ((h - 1 : ℕ) : ZMod b))
        unfold shift; omega
      have wz1 := wz.1
      have wz2 := wz.2
      have wz1' := wz'.1
      have wz2' := wz'.2
      have castI : ∀ v : ℕ, b ≤ v →
          ((((v : ℤ) + shift h r).toNat : ℕ) : ZMod b) = (v : ZMod b) + r := by
        intro v bv
        have c' := congrArg (Int.cast : ℤ → ZMod b)
          (Int.toNat_of_nonneg (show (0 : ℤ) ≤ v + shift h r by omega))
        push_cast at c'
        rw [c', cast_shift h0]
      have small : T ≤ b + c := by
        by_contra big
        exact ne2 (by rw [large T z₁ (by omega), large T z₂ (by omega), sub_self])
      have rb : (z : ZMod b) + r ≠ 0 := fun c' => by
        have := congrArg π c'
        rw [map_add, πn, map_zero, zd, πr] at this
        exact pq this
      obtain ⟨w, ww, we, wv⟩ := rel small z₁ (by omega) (by rwa [hz₁, castI z wz1])
      obtain ⟨w', ww', we', wv'⟩ := rel small z₂ (by omega)
        (by rwa [hz₂, castI z' wz1', ← e_zz])
      refine ⟨w, w', ww, ww', by rw [we, hz₁, castI z wz1, zx],
        by rw [we', hz₂, castI z' wz1', z'x], ?_⟩
      rw [wv, wv']
      exact sub_ne_zero.1 ne2
  by_contra ne
  refine forced.empty L.least hb0 (y : ZMod b) ⟨⟨y, y', wy, wy', rfl, same.symm, ne⟩, ?_, ?_⟩
  · rwa [πn]
  · rw [πn]
    intro c'
    exact pe (by linear_combination -c')

/-- **The mixed test**: a private start whose end is on the grid. -/
theorem pairs_mixed [NeZero d] [NeZero b] (L : Lists hdb B F c h) (hb0 : B 0 = 0) (cb : c < b)
    (hb : h < b) (hc : c ≤ h) (hN : c < N) (zrep : PairZero N b c C)
    {T : ℕ} (T0 : 0 < T)
    (ident : PairIdentAt F N h c C T)
    (here : ∀ z z' : ℕ, z + c < N → z' + c < N → (z : ZMod b) = z' → (z : ZMod d) ≠ 0 →
      (z : ZMod d) + T ≠ c → C T z = C T z')
    (high : ∀ T', T < T' → PrivCompared hdb N c C T')
    (y y' : ℕ) (wy : InWindow N b T y) (wy' : InWindow N b T y') (same : (y : ZMod b) = y')
    (py : (y : ZMod d) ≠ 0) (pe : (y : ZMod d) + T = c) : C T y = C T y' := by
  classical
  have h0 := L.h_pos
  have hc0 : (c : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h' => absurd (Nat.le_of_dvd L.c_pos h') (not_le.2 L.c_lt)
  set ε := ZMod.castHom hdb (ZMod d) with hε
  have εn : ∀ m : ℕ, ε (m : ZMod b) = (m : ZMod d) := fun m => map_natCast ε m
  -- a moving shift; at `h = c` it is taken different from zero
  obtain ⟨q, hqx, hq0, hmove⟩ : ∃ q : ZMod d, q ≠ -(y : ZMod d) ∧ (h = c → q ≠ 0) ∧
      B ((y : ZMod d) + q) ≠ B q := by
    by_cases e : h = c
    swap
    · obtain ⟨q, hqx, -, -, hmove⟩ :=
        exists_moving_shift (a := (c : ZMod d) - (h : ZMod d)) L.refl hc0 L.blank L.least py
      exact ⟨q, hqx, fun c' => absurd c' e, hmove⟩
    by_contra none
    have van : ∀ q : ZMod d, q ≠ 0 → q ≠ -(y : ZMod d) → B ((y : ZMod d) + q) - B q = 0 :=
      fun q q0 qx => sub_eq_zero.2 (by_contra fun c' => none ⟨q, qx, fun _ => q0, c'⟩)
    have odd : ∀ i : ZMod d, B (-i) = -B i := fun i => by
      have := L.refl i
      rwa [e, sub_self, zero_sub] at this
    have ne : (0 : ZMod d) ≠ -(y : ZMod d) := fun c' => py (neg_eq_zero.1 c'.symm)
    have total : ∑ q : ZMod d, (B ((y : ZMod d) + q) - B q) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addLeft (y : ZMod d)) B
    rw [← sum_subset (subset_univ {0, -(y : ZMod d)}) fun q _ hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      exact van q hq.1 hq.2, sum_pair ne, add_zero, hb0, sub_zero, add_neg_cancel, hb0,
      odd, zero_sub, neg_neg, ← two_mul] at total
    have By : B (y : ZMod d) = 0 := (mul_eq_zero.1 total).resolve_left two_ne_zero
    refine py (L.least _ fun i => sub_eq_zero.1 ?_)
    by_cases i0 : i = 0
    · rw [i0, add_zero, By, hb0, sub_zero]
    by_cases iy : i = -(y : ZMod d)
    · rw [iy, add_neg_cancel, hb0, odd, By, neg_zero, sub_zero]
    exact van i i0 iy
  have hxq : (y : ZMod d) + q ≠ 0 := fun e => hqx (eq_neg_of_add_eq_zero_right e)
  set S : Finset (ZMod b) := Finset.univ.filter (fun r => ε r = q) with hS
  have hmem : ∀ r, r ∈ S ↔ ε r = q := fun r => by simp [hS]
  have hSne : S.Nonempty := by
    obtain ⟨r, hr⟩ := ZMod.castHom_surjective hdb q
    exact ⟨r, (hmem r).2 hr⟩
  have facts : ∀ r : ZMod b, -(h : ℤ) < shift h r ∧ (h : ℤ) + shift h r ≤ b := fun r => by
    have := ZMod.val_lt (r + ((h - 1 : ℕ) : ZMod b))
    unfold shift
    omega
  have castI : ∀ (r : ZMod b) (v : ℕ), b ≤ v →
      ((((v : ℤ) + shift h r).toNat : ℕ) : ZMod b) = (v : ZMod b) + r := by
    intro r v bv
    have := facts r
    have c' := congrArg (Int.cast : ℤ → ZMod b)
      (Int.toNat_of_nonneg (show (0 : ℤ) ≤ v + shift h r by omega))
    push_cast at c'
    rw [c', cast_shift h0]
  have ident' : ∀ r ∈ S, ∑ u ∈ Finset.range b,
      ((F u ((y : ZMod b) + r) - F u (r + u)) * (C (T + u) (y - u) - C (T + u) (y' - u))
        + (F u ((y : ZMod b) + T - h + u) + F u (r + u))
          * (C (T + u) ((y : ℤ) + shift h r).toNat
            - C (T + u) ((y' : ℤ) + shift h r).toNat)) = 0 := by
    intro r hr
    have hr' := (hmem r).1 hr
    have rb : (y : ZMod b) + r ≠ 0 := fun c' => hxq (by
      have := congrArg ε c'
      rwa [map_add, εn, map_zero, hr'] at this)
    refine ident y y' wy wy' same r rb fun grid v hv => ?_
    have vw : InWindow N b T v ∧ (v : ZMod b) = y := by
      rcases hv with rfl | rfl
      · exact ⟨wy, rfl⟩
      · exact ⟨wy', same.symm⟩
    obtain ⟨⟨v1, v2⟩, vy⟩ := vw
    have := facts r
    set H := h - c with hH
    set t := ((h : ℤ) + shift h r).toNat with ht
    set z := ((v : ℤ) + shift h r).toNat with hz
    have tc : (t : ℤ) = h + shift h r := by omega
    have zb : (z : ZMod b) = (v : ZMod b) + r := castI r v v1
    have zt : (z : ZMod b) = (t : ZMod b) - (T + H : ℕ) := by
      have c' := congrArg (Int.cast : ℤ → ZMod b) tc
      push_cast at c'
      rw [cast_shift h0] at c'
      rw [zb, vy, Nat.cast_add, hH, Nat.cast_sub hc, c']
      linear_combination grid
    have zd : (z : ZMod d) = (y : ZMod d) + q := by
      rw [← εn, zb, vy, map_add, εn, hr']
    have zN : z + c < N := by omega
    -- the class of `z` at reach `T + H` is compared
    have zp : (z : ZMod b) ≠ 0 := fun c' => hxq (by
      rw [← zd, ← εn, c', map_zero])
    have same' : ∀ w : ℕ, w + c < N → (w : ZMod b) = z → C (T + H) z = C (T + H) w := by
      intro w wN wz
      rcases Nat.eq_zero_or_pos H with H0 | H0
      · rw [H0, Nat.add_zero]
        have q0 : q ≠ 0 := hq0 (by omega)
        exact here _ _ zN wN wz.symm (by rw [zd]; exact hxq)
          (by rw [zd]; exact fun e => q0 (by linear_combination e - pe))
      · exact high _ (by omega) _ _ zN wN wz.symm zp (Or.inl (by rw [zd]; exact hxq))
    unfold gridFix
    split_ifs with le
    · refine same' _ (by omega) ?_
      rw [zt, Nat.sub_sub, Nat.cast_sub le]
    · obtain ⟨w, wN, wz, w0⟩ := zrep (T + H) t (by omega) (by omega) (by omega)
      rw [same' w wN (by rw [wz, zt]), w0]
  have total := Finset.sum_eq_zero (s := S) ident'
  have wy1 := wy.1
  have wy2 := wy.2
  have wy1' := wy'.1
  have wy2' := wy'.2
  rw [Finset.sum_comm, Finset.sum_eq_single 0] at total
  rotate_left
  · intro u ub u0
    have ub' := mem_range.1 ub
    have Tu : T < T + u := by omega
    have second : ∀ r ∈ S, C (T + u) ((y : ℤ) + shift h r).toNat
        = C (T + u) ((y' : ℤ) + shift h r).toNat := by
      intro r hr
      have := facts r
      have e : ((((y : ℤ) + shift h r).toNat : ℕ) : ZMod d) = (y : ZMod d) + q := by
        rw [← εn, castI r y wy1, map_add, εn, (hmem r).1 hr]
      refine high _ Tu _ _ (by omega) (by omega) (by rw [castI r y wy1, castI r y' wy1', same])
        (fun c' => hxq (by rw [← e, ← εn, c', map_zero])) (Or.inl ?_)
      rwa [e]
    rw [Finset.sum_congr rfl (g := fun r =>
      (F u ((y : ZMod b) + r) - F u (r + u)) * (C (T + u) (y - u) - C (T + u) (y' - u)))
      (fun r hr => by rw [second r hr, sub_self, mul_zero, add_zero]), ← Finset.sum_mul]
    by_cases hxu : (y : ZMod d) - (u : ZMod d) = 0
    swap
    · have off : ((y - u : ℕ) : ZMod d) ≠ 0 := by
        rw [Nat.cast_sub (by omega)]
        exact hxu
      rw [high _ Tu (y - u) (y' - u) (by omega) (by omega)
        (by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), same])
        (fun c' => off (by rw [← εn, c', map_zero])) (Or.inl off), sub_self, mul_zero]
    set e : ZMod b := (y : ZMod b) - u with he
    have he0 : ε e = 0 := by
      rw [he, map_sub, εn, map_natCast]
      exact hxu
    have hperm : ∑ r ∈ S, F u ((y : ZMod b) + r) = ∑ r ∈ S, F u (r + u) := by
      refine Finset.sum_equiv (Equiv.addRight e) (fun r => ?_) (fun r _ => ?_)
      · rw [hmem, hmem, Equiv.coe_addRight, map_add, he0, add_zero]
      · rw [Equiv.coe_addRight, he]
        congr 1
        ring
    rw [Finset.sum_sub_distrib, hperm, sub_self, zero_mul]
  · intro c'
    exact absurd (mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne b))) c'
  have lead : ∀ r ∈ S,
      (F 0 ((y : ZMod b) + r) - F 0 (r + (0 : ℕ)))
          * (C (T + 0) (y - 0) - C (T + 0) (y' - 0))
        + (F 0 ((y : ZMod b) + T - h + (0 : ℕ)) + F 0 (r + (0 : ℕ)))
          * (C (T + 0) ((y : ℤ) + shift h r).toNat - C (T + 0) ((y' : ℤ) + shift h r).toNat)
      = (B ((y : ZMod d) + q) - B q) * (C T y - C T y') := by
    intro r hr
    have hr' := (hmem r).1 hr
    have lead0 : ∀ v : ZMod b, F 0 v = B (ε v) := fun v => L.leading v
    simp only [Nat.cast_zero, add_zero, Nat.sub_zero, lead0, map_add, map_sub, map_natCast, hr']
    refine add_eq_left.2 ?_
    by_cases hq : q = 0
    · have e : (y : ZMod d) + T - h = (c : ZMod d) - h - 0 := by rw [pe, sub_zero]
      rw [e, L.refl, hq, neg_add_cancel, zero_mul]
    · have := facts r
      have ez : ((((y : ℤ) + shift h r).toNat : ℕ) : ZMod d) = (y : ZMod d) + q := by
        rw [← εn, castI r y wy1, map_add, εn, hr']
      have pz : (y : ZMod d) + q ≠ 0 ∧ (y : ZMod d) + q + T ≠ c :=
        ⟨hxq, fun e => hq (by linear_combination e - pe)⟩
      have small := here ((y : ℤ) + shift h r).toNat ((y' : ℤ) + shift h r).toNat
        (by omega) (by omega) (by rw [castI r y wy1, castI r y' wy1', same])
        (by rw [ez]; exact pz.1) (by rw [ez]; exact pz.2)
      rw [small, sub_self, mul_zero]
  rw [Finset.sum_congr rfl lead, Finset.sum_const, nsmul_eq_mul] at total
  rcases mul_eq_zero.1 total with t0 | t0
  · exact absurd t0 (Nat.cast_ne_zero.2 hSne.card_pos.ne')
  · exact sub_eq_zero.1 ((mul_eq_zero.1 t0).resolve_left (sub_ne_zero.2 hmove))

/-- **The descending comparison on pairs** (`lem:two-offsets`): for two families of entries, each
the turn of the other, every reach above `c` is compared at `d`. -/
theorem compared_pairs [NeZero d] [NeZero b] {C' : ℕ → ℕ → K} (L : Lists hdb B F c h)
    (hb0 : B 0 = 0) (cb : c < b) (hb : h < b) (hc : c ≤ h) (hN : (N : ZMod d) = c)
    (cN : c < N) (rel : PairReloc N b c C) (rel' : PairReloc N b c C')
    (zrep : PairZero N b c C) (zrep' : PairZero N b c C')
    (large : ∀ T z, b + c < T → C T z = 0) (large' : ∀ T z, b + c < T → C' T z = 0)
    (ident : PairIdent F N h c C) (ident' : PairIdent F N h c C')
    (turn : ∀ T y, y + T ≤ N → C' T y = C T (N - y - T)) :
    ∀ T, c < T → PairCompared hdb N c C T ∧ PairCompared hdb N c C' T := by
  have all : ∀ n T, c < T → b + c + 1 - T = n →
      PairCompared hdb N c C T ∧ PairCompared hdb N c C' T := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro T cT hn
      by_cases big : b + c < T
      · exact ⟨fun y y' _ _ _ _ => by rw [large T y big, large T y' big],
          fun y y' _ _ _ _ => by rw [large' T y big, large' T y' big]⟩
      have ih : ∀ T', T < T' → PairCompared hdb N c C T' ∧ PairCompared hdb N c C' T' :=
        fun T' lt => IH (b + c + 1 - T') (by omega) T' (by omega) rfl
      have high : ∀ T', T < T' → PrivCompared hdb N c C T' := fun T' lt =>
        privCompared_of hdb rel large (by omega) (ih T' lt).1
      have high' : ∀ T', T < T' → PrivCompared hdb N c C' T' := fun T' lt =>
        privCompared_of hdb rel' large' (by omega) (ih T' lt).2
      have priv : PrivReloc N b c C T := fun z zN _ => rel T cT (by omega) z zN
      have priv' : PrivReloc N b c C' T := fun z zN _ => rel' T cT (by omega) z zN
      have two := pairs_two_private L hb0 cb hb hc large (by omega) (fun _ => priv) (ident T cT) high
      have two' := pairs_two_private L hb0 cb hb hc large' (by omega) (fun _ => priv') (ident' T cT) high'
      have here := privTwo_of hdb priv two
      have here' := privTwo_of hdb priv' two'
      -- the turn of a start of the window
      have back : ∀ y : ℕ, InWindow N b T y → InWindow N b T (N - y - T) ∧
          ((N - y - T : ℕ) : ZMod d) = c - y - T := by
        intro y wy
        have w1 := wy.1
        have w2 := wy.2
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hN]
      have sameb : ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
          ((N - y - T : ℕ) : ZMod b) = (N - y' - T : ℕ) := by
        intro y y' wy wy' e
        have w2 := wy.2
        have w2' := wy'.2
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_sub (by omega), e]
      have mix := fun y y' wy wy' e py pe =>
        pairs_mixed L hb0 cb hb hc cN zrep (T := T) (by omega) (ident T cT) here high
          y y' wy wy' e py pe
      have mix' := fun y y' wy wy' e py pe =>
        pairs_mixed L hb0 cb hb hc cN zrep' (T := T) (by omega) (ident' T cT) here' high'
          y y' wy wy' e py pe
      have finish : ∀ (E E' : ℕ → ℕ → K) (_ : ∀ y, y + T ≤ N → E' T y = E T (N - y - T))
          (_ : ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
            (y : ZMod d) ≠ 0 → (y : ZMod d) + T ≠ c → E T y = E T y')
          (_ : ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
            (y : ZMod d) ≠ 0 → (y : ZMod d) + T = c → E T y = E T y')
          (_ : ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
            (y : ZMod d) ≠ 0 → (y : ZMod d) + T = c → E' T y = E' T y'),
          PairCompared hdb N c E T := by
        intro E E' tu twoE mixE mixE' y y' wy wy' e off
        have w2 := wy.2
        have w2' := wy'.2
        by_cases py : (y : ZMod d) = 0
        swap
        · by_cases pe : (y : ZMod d) + T = c
          · exact mixE y y' wy wy' e py pe
          · exact twoE y y' wy wy' e py pe
        have pe : (y : ZMod d) + T ≠ c := off.resolve_left fun h' => h' py
        obtain ⟨wz, ze⟩ := back y wy
        obtain ⟨wz', -⟩ := back y' wy'
        have z0 : ((N - y - T : ℕ) : ZMod d) ≠ 0 := by
          rw [ze]
          intro h'
          exact pe (by linear_combination -h')
        have zc : ((N - y - T : ℕ) : ZMod d) + T = c := by
          rw [ze, py]
          ring
        have := mixE' _ _ wz wz' (sameb y y' wy wy' e) z0 zc
        have w1 := wz.2
        have w1' := wz'.2
        rw [tu _ (by omega), tu _ (by omega), show N - (N - y - T) - T = y by omega,
          show N - (N - y' - T) - T = y' by omega] at this
        exact this
      have turn' : ∀ y, y + T ≤ N → C T y = C' T (N - y - T) := fun y yN => by
        rw [turn T _ (by omega), show N - (N - y - T) - T = y by omega]
      exact ⟨finish C C' (turn T) two mix mix', finish C' C turn' two' mix' mix⟩
  exact fun T cT => all _ T cT rfl

end SkewExistenceAyb.Placements
