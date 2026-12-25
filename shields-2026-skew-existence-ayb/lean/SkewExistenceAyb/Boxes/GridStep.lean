/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.Assembly

/-!
# The clearing of earlier products

The passage of `subsec:component-projection` from `eq:old-regular` to "only a simultaneous grid
pair can remain", on the true larger box (`clear_grade`, for every `r ≤ N - m`), and hence
`GridStepStatement`.  Below a grid, if every entry of total `m + r` with both exponents off `L ℤ`
vanishes, then every entry of that total lies on `L ℤ`.

The list `y^v` is shown to have period `p` on the private positions of `[-e, n + e - v]`, for
`v ≡ r` modulo `L` and by induction on `v`: first the period `m - Q` from the normalized site, then
the period `i` from each site of the first diagonal.  The exceptional entry is then cleared at a
site `I ≥ p` by a mean, and at a site `I < p` through its mirror site.

**Differs from the paper's route.**  The projection on characters at the mirror site is replaced by
the same leading-term argument in the group algebra, which is reduced.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers

/-! ## Two general facts -/

/-- In a reduced ring, if the convolution of two sequences vanishes through degree `K`, then each
single product of degree at most `K` vanishes. -/
theorem mul_eq_zero_of_conv {R : Type*} [CommRing R] [IsReduced R] (a b : ℕ → R) (K : ℕ)
    (h : ∀ n ≤ K, ∑ t ∈ range (n + 1), a t * b (n - t) = 0) :
    ∀ t s, t + s ≤ K → a t * b s = 0 := by
  have main : ∀ n, ∀ t s, t + s = n → n ≤ K → a t * b s = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t s ts nK
      refine IsReduced.eq_zero _ ⟨2, ?_⟩
      have e := congrArg (fun z => z * (a t * b s)) (h n nK)
      simp only [zero_mul, sum_mul] at e
      rw [sum_eq_single t] at e
      · rw [show n - t = s by omega] at e
        rw [pow_two]
        exact e
      · intro i hi ne
        rw [mem_range] at hi
        rcases lt_or_gt_of_ne ne with c | c
        · have := ih (i + s) (by omega) i s rfl (by omega)
          linear_combination (b (n - i) * a t) * this
        · have := ih (t + (n - i)) (by omega) t (n - i) rfl (by omega)
          linear_combination (a i * b s) * this
      · exact fun c => absurd (mem_range.2 (by omega)) c
  exact fun t s ts => main _ t s rfl ts

/-- A list on a cycle with the period `i` for each `i` of a set generating `p ℤ` has period `p`. -/
theorem periodic_of_closure {G K : Type*} [AddCommGroup G] {f : G → K} (φ : ℤ →+ G)
    {s : Set ℤ} {p : ℤ} (hs : AddSubgroup.closure s = AddSubgroup.zmultiples p)
    (per : ∀ i ∈ s, Periodic f (φ i)) : Periodic f (φ p) := by
  let H : AddSubgroup ℤ :=
    { carrier := {d | Periodic f (φ d)}
      zero_mem' := fun x => by rw [map_zero, add_zero]
      add_mem' := fun ha hb => by
        change Periodic f (φ (_ + _))
        rw [map_add]
        exact Periodic.add_period ha hb
      neg_mem' := fun ha => by
        change Periodic f (φ (-_))
        rw [map_neg]
        exact Periodic.neg ha }
  have le : AddSubgroup.closure s ≤ H := (AddSubgroup.closure_le H).2 per
  exact le (hs ▸ AddSubgroup.mem_zmultiples p)

/-! ## The list of one class -/

variable {F B : Diagram} {N m n Q t D q₀ p l L : ℕ} {h : Coequal F B N} {W : ℤ → HField}
  {X Y : ℕ → ℕ → HField} {C : ZMod L → HField}

/-- `x_{n-I}^w = X'_{I, m-I+w}`, zero at a negative exponent. -/
noncomputable def xx (X : ℕ → ℕ → HField) (m I w : ℕ) : HField :=
  if I ≤ m + w then X I (m + w - I) else 0

/-- `y_j^v = Y'_{n-j, j+v}` at an integer position, zero at a negative exponent. -/
private noncomputable def yz (Y : ℕ → ℕ → HField) (n v : ℕ) (j : ℤ) : HField :=
  if j ≤ n ∧ 0 ≤ j + v then Y (n - j).toNat (j + v).toNat else 0

/-- The list `y^v` on the residues of the class `c`, read on a cycle of length `M`. -/
private noncomputable def cls (Y : ℕ → ℕ → HField) (n L : ℕ) (c : ZMod L) (M v : ℕ)
    (z : ZMod M) : HField :=
  if (z.val : ZMod L) = c then yz Y n v z.val else 0

private theorem val_add_class {M : ℕ} [NeZero M] (LM : L ∣ M) (z w : ZMod M) :
    (((z + w).val : ℕ) : ZMod L) = (z.val : ZMod L) + (w.val : ZMod L) := by
  have e : ∀ u : ZMod M, ((u.val : ℕ) : ZMod L) = ZMod.castHom LM (ZMod L) u := fun u => by
    conv_rhs => rw [← ZMod.natCast_zmod_val u]
    rw [map_natCast]
  rw [e, e, e, map_add]

private theorem val_cast_class {M : ℕ} [NeZero M] (LM : L ∣ M) (a : ℕ) :
    ((((a : ZMod M)).val : ℕ) : ZMod L) = a := by
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod_of_dvd a LM

/-! ## The equation at one site -/

/-- The data of one grade: the grid below `m + r` and the vanishing of the off-off entries. -/
structure Cleared (N m n L r : ℕ) (X : ℕ → ℕ → HField) : Prop where
  grid : Grid N L (m + r) X
  off : ∀ u v, u + v = m + r → ¬L ∣ u → ¬L ∣ v → X u v = 0

/-- The facts about one stage used below. -/
structure Basis (N m n L l p : ℕ) (X Y : ℕ → ℕ → HField) (C : ZMod L → HField)
    (W : ℤ → HField) : Prop where
  red : Reduced N m n X Y
  prof : Profile N m n X Y L C
  lt : m < n
  le : n ≤ N
  dvd : L ∣ l
  strip : N - n < L
  reduced : L < l → L ∣ n - m
  l_dvd : l ∣ p
  l_pos : 0 < l
  lead : l = L → ¬p ∣ n → ∀ j : ℕ, 0 < j → j < n → diagList Y n j = W j
  periodic : Periodic W l
  odd : ∀ i : ℤ, W (n - i) = -W i
  cycle : l = L → ∀ j : ℕ, 0 < j → j < n → ¬L ∣ n - j → C j = W j

/-- At a site `a = n - I` with `L ∣ I`, a mixed leg forces the diagonal value at `a` to be the
value of the cycle. -/
theorem diag_site [NeZero L] (S : Basis N m n L l p X Y C W) {I : ℕ} (I0 : 0 < I)
    (In : I < n) (LI : L ∣ I) (rho : ¬L ∣ n) : diagList Y n (n - I) = C ((n - I : ℕ) : ZMod L) := by
  have lL : l = L := by
    rcases (Nat.le_of_dvd S.l_pos S.dvd).lt_or_eq with c | c
    · refine absurd ?_ rho
      have := dvd_add S.prof.dvd_m (S.reduced c)
      rwa [Nat.add_sub_cancel' S.lt.le] at this
    · exact c.symm
  have pn : ¬p ∣ n := fun c => rho ((lL ▸ S.l_dvd).trans c)
  have L0 := NeZero.pos L
  have Ln : L < n := by
    have := S.prof.three
    have := S.lt
    omega
  have old : ¬L ∣ n - L := fun d => rho (by
    have := dvd_add d (dvd_refl L)
    rwa [Nat.sub_add_cancel Ln.le] at this)
  have per : Periodic W (L : ℤ) := lL ▸ S.periodic
  have WI : W I = W 0 := by
    obtain ⟨k, hk⟩ := LI
    have := per.int_mul (k : ℤ) 0
    rw [zero_add] at this
    rw [hk]
    push_cast
    rw [mul_comm]
    exact this
  have WL : W L = W 0 := by simpa using per 0
  have C0 : C 0 = W 0 := by
    have := S.cycle lL L L0 Ln old
    rwa [ZMod.natCast_self, WL] at this
  have Ca : C ((n - I : ℕ) : ZMod L) = -C 0 := by
    have := S.prof.odd 0
    rw [sub_zero] at this
    rw [← this, Nat.cast_sub In.le, (ZMod.natCast_eq_zero_iff I L).2 LI, sub_zero]
  rw [S.lead lL pn (n - I) (by omega) (by omega), Ca, C0,
    show ((n - I : ℕ) : ℤ) = (n : ℤ) - I by omega, S.odd, WI]

/-- One exponent of `eq:two-box-term` on the larger box: `Y'_{c, n+v-c}`, zero at a negative
exponent. -/
noncomputable def yy (Y : ℕ → ℕ → HField) (n c v : ℕ) : HField :=
  if c ≤ n + v then Y c (n + v - c) else 0

/-- One cyclic term of `eq:polarized` in the exponents of the three sites. -/
theorem pol_ext_local (skewX : ∀ i j, X i j = -X j i) (skewY : ∀ i j, Y i j = -Y j i)
    (belowX : ∀ i j, i ≤ N → j ≤ N → i + j < m → X i j = 0)
    (belowY : ∀ i j, i ≤ N → j ≤ N → i + j < n → Y i j = 0)
    {r a b c : ℕ} (aN : a ≤ N) (bN : b ≤ N)
    (cN : c ≤ N) (s : a + b + c = m + n + r) :
    ∑ p ∈ range (b + 1), X a p * Y (b - p) c + ∑ p ∈ range (a + 1), X p b * Y c (a - p)
      = -∑ w ∈ range (r + 1), (xx X m a w + xx X m b w) * yy Y n c (r - w) := by
  have half : ∀ a b : ℕ, a ≤ N → b ≤ N → a + b + c = m + n + r →
      ∑ p ∈ range (b + 1), X a p * Y (b - p) c
        = -∑ w ∈ range (r + 1), xx X m a w * yy Y n c (r - w) := by
    intro a b aN bN s
    set f : ℕ → HField := fun p => X a p * Y (b - p) c with hf
    have small : ∀ p, p ≤ b → f p ≠ 0 → m ≤ a + p ∧ a + p - m ≤ r := by
      intro p hp ne
      constructor
      · by_contra d
        exact ne (by rw [hf]; dsimp only; rw [belowX _ _ aN (by omega) (by omega), zero_mul])
      · by_contra d
        exact ne (by
          rw [hf]; dsimp only; rw [belowY _ _ (by omega) cN (by omega), mul_zero])
    have term : ∀ w, w ≤ r → a ≤ m + w → m + w - a ≤ b →
        f (m + w - a) = -(xx X m a w * yy Y n c (r - w)) := by
      intro w wr c1 c2
      have c3 : c ≤ n + (r - w) := by omega
      rw [hf]
      dsimp only
      rw [xx, ite_eq_left c1, yy, ite_eq_left c3, skewY,
        show b - (m + w - a) = n + (r - w) - c by omega, mul_neg]
    have cond : ∀ w, w ≤ r → -(xx X m a w * yy Y n c (r - w)) ≠ 0 →
        a ≤ m + w ∧ m + w - a ≤ b := by
      intro w wr ne
      constructor
      · by_contra d
        exact ne (by rw [xx, ite_eq_right d, zero_mul, neg_zero])
      · by_contra d
        exact ne (by rw [yy, ite_eq_right (by omega : ¬c ≤ n + (r - w)), mul_zero, neg_zero])
    rw [← sum_neg_distrib]
    symm
    refine sum_bij_ne_zero (fun w _ _ => m + w - a) ?_ ?_ ?_ ?_
    · intro w hw ne
      rw [mem_range] at hw ⊢
      have := (cond w (by omega) ne).2
      omega
    · intro w1 h1 n1 w2 h2 n2 e
      rw [mem_range] at h1 h2
      have := cond w1 (by omega) n1
      have := cond w2 (by omega) n2
      omega
    · intro p hp ne
      rw [mem_range] at hp
      obtain ⟨c1, c2⟩ := small p (by omega) ne
      have ep : m + (a + p - m) - a = p := by omega
      have t := term (a + p - m) c2 (by omega) (by omega)
      rw [ep] at t
      exact ⟨a + p - m, mem_range.2 (by omega), t ▸ ne, ep⟩
    · intro w hw ne
      rw [mem_range] at hw
      obtain ⟨c1, c2⟩ := cond w (by omega) ne
      exact (term w (by omega) c1 c2).symm
  have e : ∑ p ∈ range (a + 1), X p b * Y c (a - p)
      = ∑ p ∈ range (a + 1), X b p * Y (a - p) c := by
    refine sum_congr rfl fun p _ => ?_
    rw [skewX p, skewY c, neg_mul_neg]
  rw [half a b aN bN s, e, half b a bN aN (by omega), ← neg_add, ← sum_add_distrib]
  simp only [add_mul]

/-- **`eq:two-box-term` at one tested total.** -/
theorem two_box_ext_local (skewX : ∀ i j, X i j = -X j i) (skewY : ∀ i j, Y i j = -Y j i)
    (belowX : ∀ i j, i ≤ N → j ≤ N → i + j < m → X i j = 0)
    (belowY : ∀ i j, i ≤ N → j ≤ N → i + j < n → Y i j = 0)
    {r a b c : ℕ} (aN : a ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (s : a + b + c = m + n + r)
    (pol :
      (∑ p ∈ range (b + 1), X a p * Y (b - p) c + ∑ p ∈ range (a + 1), X p b * Y c (a - p))
        + (∑ p ∈ range (c + 1), X b p * Y (c - p) a + ∑ p ∈ range (b + 1), X p c * Y a (b - p))
        + (∑ p ∈ range (a + 1), X c p * Y (a - p) b + ∑ p ∈ range (c + 1), X p a * Y b (c - p)) = 0) :
    ∑ w ∈ range (r + 1), (xx X m a w * (yy Y n b (r - w) + yy Y n c (r - w))
      + xx X m b w * (yy Y n c (r - w) + yy Y n a (r - w))
      + xx X m c w * (yy Y n a (r - w) + yy Y n b (r - w))) = 0 := by
  have H := pol
  rw [pol_ext_local skewX skewY belowX belowY aN bN cN s,
    pol_ext_local skewX skewY belowX belowY (r := r) bN cN aN (by omega),
    pol_ext_local skewX skewY belowX belowY (r := r) cN aN bN (by omega),
    ← neg_add, ← neg_add, neg_eq_zero, ← sum_add_distrib, ← sum_add_distrib] at H
  rw [← H]
  exact sum_congr rfl fun w _ => by ring

/-- **`eq:two-box-term` on the larger box.** -/
theorem two_box_ext (R : Reduced N m n X Y) {r a b c : ℕ} (aN : a ≤ N) (bN : b ≤ N)
    (cN : c ≤ N) (s : a + b + c = m + n + r) :
    ∑ w ∈ range (r + 1), (xx X m a w * (yy Y n b (r - w) + yy Y n c (r - w))
      + xx X m b w * (yy Y n c (r - w) + yy Y n a (r - w))
      + xx X m c w * (yy Y n a (r - w) + yy Y n b (r - w))) = 0 :=
  two_box_ext_local R.skewX R.skewY R.belowX R.belowY aN bN cN s (R.pol a aN b bN c cN)

 /-- The restricted data needed by the mixed tests up to cost `r`. -/
structure LocalControl (N m n r : ℕ) (X Y : ℕ → ℕ → HField) : Prop where
  skewX : ∀ i j, X i j = -X j i
  skewY : ∀ i j, Y i j = -Y j i
  rowX : ∀ j, X 0 j = 0
  rowY : ∀ j, Y 0 j = 0
  twoBox : ∀ v ≤ r, ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N, a + b + c = m + n + v →
    ∑ w ∈ range (v + 1), (xx X m a w * (yy Y n b (v - w) + yy Y n c (v - w))
      + xx X m b w * (yy Y n c (v - w) + yy Y n a (v - w))
      + xx X m c w * (yy Y n a (v - w) + yy Y n b (v - w))) = 0

/-- Global reduction provides the local data for every cutoff. -/
theorem Reduced.localControl (R : Reduced N m n X Y) (r : ℕ) : LocalControl N m n r X Y :=
  ⟨R.skewX, R.skewY, R.rowX, R.rowY,
    fun _ _ _ ha _ hb _ hc total => two_box_ext R ha hb hc total⟩

/-- At a site `I` with `L ∣ I`, when `ρ ≢ 0`, the diagonal value is that of the cycle. -/
private theorem diag_exp [NeZero L] (S : Basis N m n L l p X Y C W) {I : ℕ} (I0 : 0 < I)
    (IN : I ≤ N) (LI : L ∣ I) (rho : ¬L ∣ n) : -yy Y n I 0 = C ((n : ZMod L) - I) := by
  have cI : (I : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff I L).2 LI
  rcases lt_trichotomy I n with c | rfl | c
  · have := diag_site S I0 c LI rho
    rw [diagList, ite_eq_left (by omega : n - I ≤ n), show n - (n - I) = I by omega,
      Nat.cast_sub c.le] at this
    rw [yy, ite_eq_left (by omega : I ≤ n + 0), show n + 0 - I = n - I by omega, S.red.skewY,
      neg_neg]
    exact this
  · exact absurd LI rho
  · have z := S.prof.blank (I - n) (by omega) (by omega)
    rw [yy, ite_eq_right (by omega : ¬I ≤ n + 0), neg_zero, ← z, Nat.cast_sub c.le, neg_sub]

/-- **`eq:old-regular`.**  At the site `I` with `L ∣ I`, at a grade `v ≤ r`, on a private
position `j` of the larger box. -/
private theorem site [NeZero L] {Xbase : ℕ → ℕ → HField} (S : Basis N m n L l p Xbase Y C W)
    {r : ℕ} (R : LocalControl N m n r X Y) (rN : r ≤ N - m)
    (T : Cleared N m n L r X) {v : ℕ} (v1 : 1 ≤ v) (vr : v ≤ r) {I : ℕ} {j : ℤ} (I0 : 0 < I)
    (IN : I ≤ N) (LI : L ∣ I) (jn : j ≤ n) (je : -((N - n : ℕ) : ℤ) ≤ j)
    (c0 : 0 ≤ (m : ℤ) + v + j - I) (cN : (m : ℤ) + v + j - I ≤ N) (j1 : (j : ZMod L) ≠ n)
    (j2 : ((j + v : ℤ) : ZMod L) ≠ 0) :
    ∑ w ∈ range v, xx X m I w * (yz Y n (v - w) j - yz Y n (v - w) (j + ((m : ℤ) + w - I)))
      = xx X m I v * (C j - C ((j + v : ℤ) : ZMod L)) := by
  have mn := S.lt
  have nN := S.le
  have colX : ∀ u, X u 0 = 0 := fun u => by rw [R.skewX, R.rowX, neg_zero]
  have Lm := S.prof.dvd_m
  have cm : (m : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff m L).2 Lm
  have cI : (I : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff I L).2 LI
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = n - j := ⟨((n : ℤ) - j).toNat, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = m + v + j - I := ⟨((m : ℤ) + v + j - I).toNat, by omega⟩
  have bN : b ≤ N := by omega
  have cN' : c ≤ N := by omega
  have sum : I + b + c = m + n + v := by omega
  have cb : (b : ZMod L) = n - j := by
    have := congrArg (fun z : ℤ => (z : ZMod L)) hb
    simpa using this
  have cc : (c : ZMod L) = ((j + v : ℤ) : ZMod L) := by
    have := congrArg (fun z : ℤ => (z : ZMod L)) hc
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_add, cm, cI, zero_add, sub_zero] at this
    rw [this, Int.cast_add, Int.cast_natCast, add_comm]
  have Lb : ¬L ∣ b := fun d => j1 (by
    rw [(ZMod.natCast_eq_zero_iff b L).2 d, eq_comm, sub_eq_zero] at cb
    exact cb.symm)
  have Lc : ¬L ∣ c := fun d => j2 (by rw [← cc, (ZMod.natCast_eq_zero_iff c L).2 d])
  -- the mixed sites carry nothing below the grade `v`
  have mixed : ∀ s ≤ N, ¬L ∣ s → ∀ w ≤ v, xx X m s w ≠ 0 → w = v ∧ L ∣ m + v - s ∧ s ≤ m + v := by
    intro s sN ns w wv nz
    unfold xx at nz
    split_ifs at nz with d
    swap
    · exact absurd rfl nz
    have g : w < r → False := fun wr =>
      ns (T.grid _ _ sN (by omega) (by omega) nz).1
    have wv' : w = v := by
      by_contra e
      exact g (by omega)
    subst wv'
    refine ⟨rfl, ?_, d⟩
    by_contra e
    rcases vr.lt_or_eq with lt | rfl
    · exact g lt
    · exact nz (T.off _ _ (by omega) ns e)
  -- the diagonal values
  set β : ℕ → HField := fun s => -yy Y n s 0 with hβ
  set γ : ℕ → HField := fun s => C ((n : ZMod L) - s) with hγ
  have bγ : ∀ s ≤ N, ¬L ∣ s → s ≠ n → β s = γ s := by
    intro s sN ns sn
    rcases lt_or_gt_of_ne sn with d | d
    · have s0 : 0 < s := Nat.pos_of_ne_zero fun e => ns (e ▸ dvd_zero L)
      have := S.prof.value (n - s) (by omega) (by omega)
        (Or.inl (by rwa [Nat.sub_sub_self d.le]))
      rw [diagList, ite_eq_left (by omega : n - s ≤ n), Nat.sub_sub_self d.le,
        Nat.cast_sub d.le] at this
      simp only [hβ, hγ]
      rw [yy, ite_eq_left (by omega : s ≤ n + 0), show n + 0 - s = n - s by omega, R.skewY,
        neg_neg]
      exact this
    · have z := S.prof.blank (s - n) (by omega) (by omega)
      simp only [hβ, hγ]
      rw [yy, ite_eq_right (by omega : ¬s ≤ n + 0), neg_zero, ← z, Nat.cast_sub d.le, neg_sub]
  have bn : β n = 0 := by
    simp only [hβ]
    rw [yy, ite_eq_left (by omega : n ≤ n + 0), show n + 0 - n = 0 by omega, R.skewY, R.rowY,
      neg_zero, neg_zero]
  -- a literal zero position: the other site is the skew mate
  have mate : ∀ s, I + n + s = m + n + v → xx X m s v = -xx X m I v := by
    intro s e
    unfold xx
    rw [ite_eq_left (by omega : s ≤ m + v), ite_eq_left (by omega : I ≤ m + v),
      show m + v - s = I by omega, show s = m + v - I by omega, R.skewX]
  -- a mixed leg, with `s` the mixed site and `o` the other private site
  have leg : ∀ s o : ℕ, s ≤ N → o ≤ N → ¬L ∣ s → ¬L ∣ o → I + s + o = m + n + v →
      xx X m s v * (β o + β I) = xx X m s v * (if o = n then -C 0 else 0) := by
    intro s o sN oN ns no e
    by_cases z : xx X m s v = 0
    · rw [z, zero_mul, zero_mul]
    obtain ⟨-, d, sm⟩ := mixed s sN ns v le_rfl z
    have cs : (s : ZMod L) = v := by
      have := (ZMod.natCast_eq_zero_iff _ L).2 d
      rw [Nat.cast_sub sm, Nat.cast_add, cm, zero_add, sub_eq_zero] at this
      exact this.symm
    have co : (o : ZMod L) = n := by
      have := congrArg (fun z : ℕ => (z : ZMod L)) e
      simp only [Nat.cast_add, cm, cI, zero_add, cs] at this
      linear_combination this
    have rho : ¬L ∣ n := fun d' => no ((ZMod.natCast_eq_zero_iff o L).1
      (by rw [co, (ZMod.natCast_eq_zero_iff n L).2 d']))
    have bI : β I = γ I := diag_exp S I0 IN LI rho
    have sum0 : γ o + γ I = 0 := by
      have o0 := S.prof.odd 0
      rw [sub_zero] at o0
      simp only [hγ, co, cI, sub_self, sub_zero]
      rw [o0, add_neg_cancel]
    congr 1
    split_ifs with hon
    · have g : γ n = C 0 := by simp only [hγ, sub_self]
      rw [hon] at sum0 ⊢
      rw [bn, bI, zero_add]
      linear_combination sum0 - g
    · rw [bγ o oN no hon, bI]
      exact sum0
  have H := R.twoBox v vr I IN b bN c cN' sum
  rw [sum_range_succ] at H
  have yb : ∀ u, yy Y n b u = yz Y n u j := by
    intro u
    unfold yy yz
    by_cases d : b ≤ n + u
    · rw [ite_eq_left d, ite_eq_left (by omega : j ≤ n ∧ 0 ≤ j + u),
        show (n - j : ℤ).toNat = b by omega, show (j + u).toNat = n + u - b by omega]
    · rw [ite_eq_right d, ite_eq_right (by omega : ¬(j ≤ n ∧ 0 ≤ j + u))]
  have lower : ∑ w ∈ range v, (xx X m I w * (yy Y n b (v - w) + yy Y n c (v - w))
      + xx X m b w * (yy Y n c (v - w) + yy Y n I (v - w))
      + xx X m c w * (yy Y n I (v - w) + yy Y n b (v - w)))
      = ∑ w ∈ range v, xx X m I w
        * (yz Y n (v - w) j - yz Y n (v - w) (j + ((m : ℤ) + w - I))) := by
    refine sum_congr rfl fun w hw => ?_
    rw [mem_range] at hw
    have zb : xx X m b w = 0 := by
      by_contra d
      exact hw.ne (mixed b bN Lb w hw.le d).1
    have zc : xx X m c w = 0 := by
      by_contra d
      exact hw.ne (mixed c cN' Lc w hw.le d).1
    rw [zb, zc, zero_mul, zero_mul, add_zero, add_zero]
    by_cases x0 : xx X m I w = 0
    · rw [x0, zero_mul, zero_mul]
    have Iw : I ≤ m + w := by
      by_contra d
      exact x0 (ite_eq_right d)
    have yc : yy Y n c (v - w) = -yz Y n (v - w) (j + ((m : ℤ) + w - I)) := by
      unfold yy yz
      by_cases d : c ≤ n + (v - w)
      · rw [ite_eq_left d, ite_eq_left (by omega : j + ((m : ℤ) + w - I) ≤ n ∧
            0 ≤ j + ((m : ℤ) + w - I) + (v - w : ℕ)), R.skewY,
          show (n - (j + ((m : ℤ) + w - I)) : ℤ).toNat = n + (v - w) - c by omega,
          show (j + ((m : ℤ) + w - I) + (v - w : ℕ)).toNat = c by omega]
      · rw [ite_eq_right d, ite_eq_right (by omega : ¬(j + ((m : ℤ) + w - I) ≤ n ∧
          0 ≤ j + ((m : ℤ) + w - I) + (v - w : ℕ))), neg_zero]
    rw [yb, yc, ← sub_eq_add_neg]
  rw [lower, Nat.sub_self] at H
  have y0 : ∀ s, yy Y n s 0 = -β s := fun s => by simp only [hβ, neg_neg]
  rw [y0 I, y0 b, y0 c] at H
  -- the three legs of grade `v`
  have top : xx X m I v * (β b + β c) + xx X m b v * (β c + β I)
      + xx X m c v * (β I + β b) = xx X m I v * (C j - C ((j + v : ℤ) : ZMod L)) := by
    have gb : γ b = C j := by
      simp only [hγ, cb]
      rw [sub_sub_cancel]
    have gc : γ c = -C ((j + v : ℤ) : ZMod L) := by
      simp only [hγ, cc]
      exact S.prof.odd _
    have l1 := leg b c bN cN' Lb Lc (by omega)
    have l2 := leg c b cN' bN Lc Lb (by omega)
    rw [add_comm (β I), l1, l2, sub_eq_add_neg, ← gb, ← gc]
    have gn : γ n = C 0 := by simp only [hγ, sub_self]
    have main : β b + β c = γ b + γ c + (if b = n then -C 0 else 0)
        + (if c = n then -C 0 else 0) := by
      have one : ∀ s ≤ N, ¬L ∣ s → β s = γ s + (if s = n then -C 0 else 0) := by
        intro s sN ns
        split_ifs with d
        · rw [d, bn, gn, add_neg_cancel]
        · rw [bγ s sN ns d, add_zero]
      rw [one b bN Lb, one c cN' Lc]
      ring
    have m1 : (if b = n then -C 0 else 0) * (xx X m I v + xx X m c v) = 0 := by
      split_ifs with d
      · rw [mate c (by omega), add_neg_cancel, mul_zero]
      · rw [zero_mul]
    have m2 : (if c = n then -C 0 else 0) * (xx X m I v + xx X m b v) = 0 := by
      split_ifs with d
      · rw [mate b (by omega), add_neg_cancel, mul_zero]
      · rw [zero_mul]
    rw [main]
    linear_combination m1 + m2
  rw [← top]
  linear_combination H

/-! ## Means over one class -/

/-- A mean of differences over one class vanishes, so a constant equal to it is zero. -/
private theorem mean_class [NeZero L] {M : ℕ} [NeZero M] (LM : L ∣ M) (c : ZMod L) (s : Finset ℕ)
    (a : ℕ → HField) (g : ℕ → ZMod M → HField) (t : ℕ → ZMod M) (K : HField)
    (supp : ∀ w ∈ s, a w ≠ 0 → (∀ z : ZMod M, (z.val : ZMod L) ≠ c → g w z = 0) ∧
      (((t w).val : ℕ) : ZMod L) = 0)
    (eq : ∀ z : ZMod M, (z.val : ZMod L) = c → ∑ w ∈ s, a w * (g w z - g w (z + t w)) = K) :
    K = 0 := by
  classical
  have all : ∀ z : ZMod M, ∑ w ∈ s, a w * (g w z - g w (z + t w))
      = if (z.val : ZMod L) = c then K else 0 := by
    intro z
    split_ifs with hz
    · exact eq z hz
    refine sum_eq_zero fun w hw => ?_
    by_cases a0 : a w = 0
    · rw [a0, zero_mul]
    obtain ⟨sp, tc⟩ := supp w hw a0
    rw [sp z hz, sp (z + t w) (by rwa [val_add_class LM, tc, add_zero]), sub_zero, mul_zero]
  have zero : ∑ z : ZMod M, ∑ w ∈ s, a w * (g w z - g w (z + t w)) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun w _ => ?_
    rw [← mul_sum, sum_sub_distrib,
      show ∑ z : ZMod M, g w (z + t w) = ∑ z : ZMod M, g w z from
        Equiv.sum_comp (Equiv.addRight (t w)) (g w), sub_self, mul_zero]
  simp only [all] at zero
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul] at zero
  have LlM : L ≤ M := Nat.le_of_dvd (NeZero.pos M) LM
  have mem : ((c.val : ℕ) : ZMod M) ∈ univ.filter fun z : ZMod M => (z.val : ZMod L) = c := by
    rw [mem_filter]
    exact ⟨mem_univ _, by rw [val_cast_class LM, ZMod.natCast_zmod_val]⟩
  exact (mul_eq_zero.1 zero).resolve_left
    (Nat.cast_ne_zero.2 (card_ne_zero_of_mem mem))

/-- Off the multiples of `L` some private class has a nonzero increment. -/
private theorem exists_class [NeZero L] (P : Profile N m n X Y L C) {v : ℕ} (Lv : ¬L ∣ v) :
    ∃ c : ZMod L, c ≠ n ∧ c + v ≠ 0 ∧ C c ≠ C (c + v) := by
  by_contra none
  push Not at none
  refine Lv ((ZMod.natCast_eq_zero_iff v L).1 (P.least _ fun c => ?_))
  have total : ∑ c : ZMod L, (C (c + v) - C c) = 0 := by
    rw [sum_sub_distrib, show ∑ c : ZMod L, C (c + v) = ∑ c : ZMod L, C c from
      Equiv.sum_comp (Equiv.addRight (v : ZMod L)) C, sub_self]
  have off : ∀ c : ZMod L, c ≠ n → c ≠ -v → C (c + v) - C c = 0 := fun c c1 c2 => by
    rw [none c c1 fun e => c2 (eq_neg_of_add_eq_zero_left e), sub_self]
  have at_n : C ((n : ZMod L) + v) - C (n : ZMod L) = C (-v + v) - C (-v) := by
    have a := P.odd (-(v : ZMod L))
    have b := P.odd 0
    rw [sub_neg_eq_add] at a
    rw [sub_zero] at b
    rw [a, b, neg_add_cancel]
    ring
  have zero : C (-(v : ZMod L) + v) - C (-v) = 0 := by
    by_cases e : (n : ZMod L) = -v
    · rw [sum_eq_single (-(v : ZMod L))] at total
      · exact total
      · exact fun c _ ne => off c (e ▸ ne) ne
      · exact fun c' => absurd (mem_univ _) c'
    · rw [sum_eq_add (n : ZMod L) (-(v : ZMod L)) e] at total
      · rw [at_n] at total
        have : (2 : HField) * (C (-(v : ZMod L) + v) - C (-v)) = 0 := by
          linear_combination total
        exact (mul_eq_zero.1 this).resolve_left two_ne_zero
      · exact fun c _ ne => off c ne.1 ne.2
      · exact fun c' => absurd (mem_univ _) c'
      · exact fun c' => absurd (mem_univ _) c'
  by_cases c1 : c = n
  · rw [c1]
    exact sub_eq_zero.1 (at_n.trans zero)
  by_cases c2 : c = -v
  · rw [c2]
    exact sub_eq_zero.1 zero
  exact sub_eq_zero.1 (off c c1 c2)

/-- A difference operator on the group algebra of a cycle, read at a point. -/
private theorem coeff_diff {M : ℕ} [NeZero M] (c : HField) (s x : ZMod M)
    (d : AddMonoidAlgebra HField (ZMod M)) :
    (c • (1 - AddMonoidAlgebra.single (-s) 1) * d).coeff x = c * (d.coeff x - d.coeff (x + s)) := by
  have e : (AddMonoidAlgebra.single (-s) (1 : HField) * d).coeff x = d.coeff (x + s) := by
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (x + s) (fun m' _ => ?_), one_mul]
    constructor
    · rintro rfl; abel
    · rintro rfl; abel
  rw [smul_mul_assoc, sub_mul, one_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, e, smul_eq_mul]

/-! ## The clearing -/

/-- The facts about a stage used in the clearing, among them `N - n < L`. -/
theorem basis_of_stop {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (S : StopSetting h m n Q t D q₀ p l W) {X Y : ℕ → ℕ → HField}
    (change : Changed (ent h.xM) (ent h.turn.xM) X Y) {L : ℕ} [NeZero L] {C : ZMod L → HField}
    (St : Stage N m n t q₀ l L X Y C) : Basis N m n L l p X Y C W := by
  have data := S.entry
  have LD := S.leading
  have mn := S.lt
  have nN := data.nN
  obtain ⟨R, -, dY⟩ := reduced_of_changed h data.vX data.vY change
  have P := St.profile
  have L0 := NeZero.pos L
  have Lp : L ∣ p := St.dvd.trans LD.l_dvd
  have t0 : 0 < t := by
    refine Nat.pos_of_ne_zero fun c => data.activeY ?_
    have R0 := (reduced_of_changed h data.vX data.vY Changed.refl).1
    rw [c, R0.rowY]
  have eL : N - n < L := by
    by_contra c
    have zero : ∀ y : ZMod L, C y = 0 := by
      intro y
      have vl := ZMod.val_lt (-y)
      rcases Nat.eq_zero_or_pos (-y).val with z | z
      · have := P.blank L L0 (by omega)
        rwa [ZMod.natCast_self, neg_zero, show (0 : ZMod L) = y from
          (neg_eq_zero.1 ((ZMod.val_eq_zero _).1 z)).symm] at this
      · have := P.blank (-y).val z (by omega)
        rwa [ZMod.natCast_zmod_val, neg_neg] at this
    have one : (1 : ZMod L) = 0 := P.least 1 fun y => by rw [zero, zero]
    have : L = 1 := Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff 1 L).1 (by rwa [Nat.cast_one]))
    have := St.t_lt
    omega
  have diag : ∀ j ≤ n, diagList Y n j = intList (diagList (ent h.turn.xM) n) j := by
    intro j jn
    rw [intList, ite_eq_left (Int.natCast_nonneg j), Int.toNat_natCast, diagList, diagList,
      ite_eq_left jn, ite_eq_left jn, dY j (n - j) (by omega) (by omega) (by omega)]
  refine
    { red := R
      prof := P
      lt := mn
      le := nN
      dvd := St.dvd
      strip := eL
      reduced := St.reduced
      l_dvd := LD.l_dvd
      l_pos := LD.l_pos
      lead := fun _ pn j j0 jn => ?_
      periodic := LD.least_periodic
      odd := LD.odd
      cycle := fun _ j j0 jn priv => ?_ }
  · rw [diag j jn.le]
    exact LD.free pn j (by exact_mod_cast j0) (by exact_mod_cast jn)
  · rw [← P.value j j0 jn (Or.inl priv), diag j jn.le]
    by_cases pn : p ∣ n
    · refine (LD.grid pn).2 j (by exact_mod_cast j0) (by exact_mod_cast jn) fun d => priv ?_
      exact Nat.dvd_sub (Lp.trans pn) (Lp.trans (by exact_mod_cast d))
    · exact LD.free pn j (by exact_mod_cast j0) (by exact_mod_cast jn)

/-- The changed-pair basis in the general two-box setting. -/
theorem basis_of_changed {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (S : Setting h m n Q t D q₀ p l W) {X Y : ℕ → ℕ → HField}
    (change : Changed (ent h.xM) (ent h.turn.xM) X Y) {L : ℕ} [NeZero L] {C : ZMod L → HField}
    (St : Stage N m n t q₀ l L X Y C) : Basis N m n L l p X Y C W :=
  basis_of_stop S.stopSetting change St

/-- The facts about a prepared stage used in the clearing. -/
theorem basis_of {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (S : Setting h m n Q t D q₀ p l W) {X Y : ℕ → ℕ → HField}
    (pre : Prepared h m Q p X Y) {L : ℕ} [NeZero L] {C : ZMod L → HField}
    (St : Stage N m n t q₀ l L X Y C) : Basis N m n L l p X Y C W :=
  basis_of_changed S pre.1 St

/-- **The clearing of earlier products**, on the larger box: for every `r ≤ N - m`. -/
theorem clear_grade_stop {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (S : StopSetting h m n Q t D q₀ p l W) {X Xbase Y : ℕ → ℕ → HField}
    {L : ℕ} [NeZero L] {C : ZMod L → HField} {r : ℕ}
    (basis : Basis N m n L l p Xbase Y C W) (R : LocalControl N m n r X Y)
    (dX : ∀ i j, i ≤ N → j ≤ N → i + j = m → X i j = ent h.xM i j)
    (normalized : ∀ w, 1 ≤ w → w ≤ r → ¬p ∣ w → X (m - Q) (Q + w) = 0)
    (r1 : 1 ≤ r) (rN : r ≤ N - m)
    (gridr : Grid N L (m + r) X)
    (offr : ∀ u v, u + v = m + r → ¬L ∣ u → ¬L ∣ v → X u v = 0) : Grid N L (m + r + 1) X := by
  have data := S.entry
  have LD := S.leading
  have mn := S.lt
  have nN := data.nN
  have mN := data.mN
  have P := basis.prof
  have Lm := P.dvd_m
  have L0 := NeZero.pos L
  have colX : ∀ u, X u 0 = 0 := fun u => by rw [R.skewX, R.rowX, neg_zero]
  -- it is enough to clear the exceptional entries
  have finish : (∀ u v, u + v = m + r → L ∣ u → ¬L ∣ v → X u v = 0) → Grid N L (m + r + 1) X := by
    intro clear u v hu hv uv ne
    rcases (Nat.lt_succ_iff.1 uv).lt_or_eq with c | c
    · exact gridr u v hu hv c ne
    by_cases a : L ∣ u <;> by_cases b : L ∣ v
    · exact ⟨a, b⟩
    · exact absurd (clear u v c a b) ne
    · exact absurd (by rw [R.skewX, clear v u (by omega) b a, neg_zero]) ne
    · exact absurd (offr u v c a b) ne
  refine finish fun u v uv Lu Lv => ?_
  have Lr : ¬L ∣ r := fun d => by
    have := dvd_add Lm d
    rw [← uv] at this
    exact Lv ((Nat.dvd_add_right Lu).1 this)
  -- the divisors of the first diagonal
  have Qm : Q ≤ m := by have := data.double; omega
  have Q0 : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) data.order
  have mem : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → p ∣ i := by
    intro i hi ne
    have : (i : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) :=
      LD.gen ▸ AddSubgroup.subset_closure (by
        rw [mem_support, intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast, diagList,
          ite_eq_left hi]
        exact ne)
    exact_mod_cast Int.mem_zmultiples_iff.1 this
  have pQ : p ∣ Q := mem Q Qm data.activeX
  have pm : p ∣ m := LD.p_dvd
  have p0 : 0 < p := LD.p_pos
  have Lp : L ∣ p := basis.dvd.trans LD.l_dvd
  have LQ : L ∣ Q := Lp.trans pQ
  have pQle : p ≤ Q := Nat.le_of_dvd Q0 pQ
  have active : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → Q ≤ i ∧ i ≤ m - Q := by
    intro i hi ne
    constructor
    · exact not_lt.1 fun c => ne (data.minX i c)
    · by_contra c
      refine ne ?_
      rw [h.ent_skew, neg_eq_zero]
      have := data.minX (m - i) (by omega)
      rwa [show m - (m - i) = i by omega] at this
  have mQ : 2 * Q + p ≤ m := by
    have a1 := (active Q Qm data.activeX).2
    have : p ∣ m - Q - Q := Nat.dvd_sub (Nat.dvd_sub pm pQ) pQ
    have ne : m - Q - Q ≠ 0 := fun e => by
      have o := h.diagList_odd (m := m) Qm
      rw [diagList, diagList, ite_eq_left (by omega : m - Q ≤ m), ite_eq_left Qm,
        show m - (m - Q) = m - Q by omega, show m - Q = Q by omega] at o
      have z : (2 : HField) * ent h.xM Q Q = 0 := by linear_combination o
      refine data.activeX ?_
      rw [show m - Q = Q by omega]
      exact (mul_eq_zero.1 z).resolve_left two_ne_zero
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) this
    omega
  have eL : N - n < L := basis.strip
  have T : Cleared N m n L r X := ⟨gridr, offr⟩
  have cn : ∀ d : ℕ, p ∣ d → (d : ZMod L) = 0 := fun d dd =>
    (ZMod.natCast_eq_zero_iff d L).2 (Lp.trans dd)
  have eQ : N - n < Q := lt_of_lt_of_le eL (Nat.le_of_dvd Q0 LQ)
  -- a period `d` on the private positions of the larger box propagates
  have iterate : ∀ (w d : ℕ), p ∣ d → (∀ j : ℤ, (j : ZMod L) ≠ n →
      ((j + w : ℤ) : ZMod L) ≠ 0 → -((N - n : ℕ) : ℤ) ≤ j → j + d ≤ N - w →
      yz Y n w (j + d) = yz Y n w j) →
      ∀ j k : ℤ, (d : ℤ) ∣ k - j → (j : ZMod L) ≠ n → ((j + w : ℤ) : ZMod L) ≠ 0 →
        -((N - n : ℕ) : ℤ) ≤ j → j ≤ N - w → -((N - n : ℕ) : ℤ) ≤ k → k ≤ N - w →
        yz Y n w k = yz Y n w j := by
    intro w d pd per
    have up : ∀ (s : ℕ) (j : ℤ), (j : ZMod L) ≠ n → ((j + w : ℤ) : ZMod L) ≠ 0 →
        -((N - n : ℕ) : ℤ) ≤ j → j + d * s ≤ N - w → yz Y n w (j + d * s) = yz Y n w j := by
      intro s j j1 j2 lo
      induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hi
        have e : j + d * (s + 1 : ℕ) = j + d * s + d := by push_cast; ring
        have c : ((j + d * s : ℤ) : ZMod L) = j := by
          rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, cn d pd, zero_mul, add_zero]
        have ds : (0 : ℤ) ≤ d * s := by positivity
        have d0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
        rw [e] at hi ⊢
        rw [per _ (c.symm ▸ j1) (by rw [Int.cast_add, c, ← Int.cast_add]; exact j2)
          (by omega) hi, ih (by omega)]
    intro j k ⟨s, hs⟩ j1 j2 jlo jhi klo khi
    have ck : (k : ZMod L) = j := by
      have : k = j + d * s := by rw [← hs]; ring
      rw [this, Int.cast_add, Int.cast_mul, Int.cast_natCast, cn d pd, zero_mul, add_zero]
    rcases le_or_gt 0 s with c | c
    · obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le c
      have : k = j + d * s' := by rw [← hs]; ring
      rw [this]
      exact up s' j j1 j2 jlo (by omega)
    · obtain ⟨s', hs'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -s by omega)
      have : j = k + d * s' := by rw [← hs', mul_neg, ← hs]; ring
      have r := up s' k (ck.symm ▸ j1) (by rw [Int.cast_add, ck, ← Int.cast_add]; exact j2) klo
        (by omega)
      rw [← this] at r
      exact r.symm
  have modred : ∀ (w M : ℕ), 0 < M → M + w ≤ N + 1 →
      ∀ (d : ℕ), d ∣ M → (∀ j k : ℤ, (d : ℤ) ∣ k - j →
      (j : ZMod L) ≠ n → ((j + w : ℤ) : ZMod L) ≠ 0 → -((N - n : ℕ) : ℤ) ≤ j → j ≤ N - w →
      -((N - n : ℕ) : ℤ) ≤ k → k ≤ N - w → yz Y n w k = yz Y n w j) →
      ∀ j : ℤ, (j : ZMod L) ≠ n → ((j + w : ℤ) : ZMod L) ≠ 0 → -((N - n : ℕ) : ℤ) ≤ j →
        j ≤ N - w → yz Y n w (j % M) = yz Y n w j := by
    intro w M M0 Mw d dM it j j1 j2 lo hi
    have a := Int.emod_nonneg j (show (M : ℤ) ≠ 0 by omega)
    have b := Int.emod_lt_of_pos j (show (0 : ℤ) < M by omega)
    refine it j (j % M) ?_ j1 j2 lo hi (by omega) (by omega)
    rw [show j % (M : ℤ) - j = -((M : ℤ) * (j / M)) by
      have := Int.emod_add_mul_ediv j M
      omega]
    exact (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 dM) _).neg_right
  -- the list `y^v` has period `p` on the private positions
  have period : ∀ v, 1 ≤ v → v ≤ r → (v : ZMod L) = r → ∀ j : ℤ, (j : ZMod L) ≠ n →
      ((j + v : ℤ) : ZMod L) ≠ 0 → -((N - n : ℕ) : ℤ) ≤ j → j + p ≤ N - v →
      yz Y n v (j + p) = yz Y n v j := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v IH =>
      intro v1 vr vc
      have Lv : ¬L ∣ v := fun d => Lr ((ZMod.natCast_eq_zero_iff r L).1
        (vc ▸ (ZMod.natCast_eq_zero_iff v L).2 d))
      -- the lower grades of the same class
      have low : ∀ w < v, 0 < w → L ∣ w → ∀ j k : ℤ, (p : ℤ) ∣ k - j → (j : ZMod L) ≠ n →
          ((j + (v - w : ℕ) : ℤ) : ZMod L) ≠ 0 → -((N - n : ℕ) : ℤ) ≤ j → j ≤ N - (v - w : ℕ) →
          -((N - n : ℕ) : ℤ) ≤ k → k ≤ N - (v - w : ℕ) →
          yz Y n (v - w) k = yz Y n (v - w) j := by
        intro w wv w0 Lw
        refine iterate (v - w) p dvd_rfl (IH (v - w) (by omega) (by omega) (by omega) ?_)
        rw [Nat.cast_sub wv.le, (ZMod.natCast_eq_zero_iff w L).2 Lw, sub_zero, vc]
      have shift : ∀ (w : ℕ) (j : ℤ), L ∣ w → w ≤ v →
          ((j + (v - w : ℕ) : ℤ) : ZMod L) = ((j + v : ℤ) : ZMod L) := by
        intro w j Lw wv
        rw [Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub wv,
          (ZMod.natCast_eq_zero_iff w L).2 Lw, sub_zero]
      -- the period `m - Q`, from the normalized site
      have ImQ : L ∣ m - Q := Nat.dvd_sub Lm LQ
      have xx0 : xx X m (m - Q) 0 ≠ 0 := by
        rw [xx, ite_eq_left (by omega : m - Q ≤ m + 0), show m + 0 - (m - Q) = Q by omega,
          dX _ _ (by omega) (by omega) (by omega), h.ent_skew, neg_ne_zero]
        exact data.activeX
      have norm : ∀ w ≤ v, ¬p ∣ w → 1 ≤ w → xx X m (m - Q) w = 0 := by
        intro w wv pw w1
        rw [xx, ite_eq_left (by omega : m - Q ≤ m + w), show m + w - (m - Q) = Q + w by omega]
        exact normalized w w1 (by omega) pw
      have Qper : ∀ j : ℤ, (j : ZMod L) ≠ n → ((j + v : ℤ) : ZMod L) ≠ 0 →
          -((N - n : ℕ) : ℤ) ≤ j → j + Q ≤ N - v → yz Y n v (j + Q) = yz Y n v j := by
        intro j j1 j2 lo le
        have E := site basis R rN T (v := v) v1 vr (I := m - Q) (j := j) (by omega) (by omega) ImQ
          (by omega) lo (by omega) (by omega) j1 j2
        have rhs : xx X m (m - Q) v * (C j - C ((j + v : ℤ) : ZMod L)) = 0 := by
          by_cases pv : p ∣ v
          · rw [Int.cast_add, Int.cast_natCast, cn v pv, add_zero, sub_self, mul_zero]
          · rw [norm v le_rfl pv v1, zero_mul]
        rw [rhs, sum_eq_single 0] at E
        · rw [Nat.sub_zero, show j + ((m : ℤ) + (0 : ℕ) - (m - Q : ℕ)) = j + Q by omega] at E
          exact (sub_eq_zero.1 ((mul_eq_zero.1 E).resolve_left xx0)).symm
        · intro w hw w0
          rw [mem_range] at hw
          by_cases pw : p ∣ w
          swap
          · rw [norm w hw.le pw (by omega), zero_mul]
          have Lw := Lp.trans pw
          have := low w hw (by omega) Lw j (j + ((m : ℤ) + w - (m - Q : ℕ))) (by
              rw [show j + ((m : ℤ) + w - (m - Q : ℕ)) - j = ((Q + w : ℕ) : ℤ) by omega]
              exact Int.natCast_dvd_natCast.2 (dvd_add pQ pw)) j1
            (by rw [shift w j Lw hw.le]; exact j2) lo (by omega) (by omega) (by omega)
          rw [this, sub_self, mul_zero]
        · exact fun c => absurd (mem_range.2 (by omega)) c
      have : NeZero Q := ⟨Q0.ne'⟩
      have Qit := iterate v Q pQ Qper
      -- the lists on the cycle of length `Q`
      set G : ZMod L → ℕ → ZMod Q → HField := fun c u z => cls Y n L c Q u z with hG
      have supp : ∀ c u z, (z.val : ZMod L) ≠ c → G c u z = 0 := fun c u z ne => ite_eq_right ne
      have read : ∀ c : ZMod L, c ≠ n → c + v ≠ 0 → ∀ w ≤ v, L ∣ w → ∀ j : ℤ,
          (j : ZMod L) = c → -((N - n : ℕ) : ℤ) ≤ j → j ≤ N - (v - w : ℕ) → (w = 0 ∨ w < v) →
          yz Y n (v - w) j = G c (v - w) (j : ZMod Q) := by
        intro c c1 c2 w wv Lw j jc lo le cases
        have a := Int.emod_nonneg j (show (Q : ℤ) ≠ 0 by omega)
        have zval : (((j : ZMod Q)).val : ℤ) = j % Q := ZMod.val_intCast j
        have cls' : ((((j : ZMod Q)).val : ℕ) : ZMod L) = c := by
          have e : ZMod.castHom LQ (ZMod L) (j : ZMod Q) = (j : ZMod L) := map_intCast _ j
          rw [← jc, ← e]
          conv_rhs => rw [← ZMod.natCast_zmod_val (j : ZMod Q)]
          rw [map_natCast]
        have j1 : (j : ZMod L) ≠ n := jc ▸ c1
        have j2 : ((j + (v - w : ℕ) : ℤ) : ZMod L) ≠ 0 := by
          rw [shift w j Lw wv, Int.cast_add, Int.cast_natCast, jc]; exact c2
        simp only [hG, cls, ite_eq_left cls', zval]
        rcases Nat.eq_zero_or_pos w with rfl | w0
        · rw [Nat.sub_zero] at le j2 ⊢
          exact (modred v Q Q0 (by omega) Q dvd_rfl Qit j j1 j2 lo le).symm
        · have wlt : w < v := by omega
          exact (modred (v - w) Q Q0 (by omega) p pQ (low w wlt w0 Lw) j j1 j2 lo le).symm
      -- the lower lists have period `p` on the cycle
      have Gper : ∀ c : ZMod L, c ≠ n → c + v ≠ 0 → ∀ w < v, 0 < w → L ∣ w →
          Periodic (G c (v - w)) (p : ZMod Q) := by
        intro c c1 c2 w wv w0 Lw z
        have zQ := ZMod.val_lt z
        have cz : ((((z + (p : ZMod Q)).val : ℕ)) : ZMod L) = (z.val : ZMod L) := by
          rw [val_add_class LQ, val_cast_class LQ, cn p dvd_rfl, add_zero]
        by_cases zc : (z.val : ZMod L) = c
        swap
        · rw [supp c _ _ zc, supp c _ _ (cz.symm ▸ zc)]
        have e : z + (p : ZMod Q) = (((z.val : ℤ) + p : ℤ) : ZMod Q) := by
          rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
        have j1 : ((z.val : ℤ) : ZMod L) ≠ n := by rw [Int.cast_natCast, zc]; exact c1
        have j2 : (((z.val : ℤ) + (v - w : ℕ) : ℤ) : ZMod L) ≠ 0 := by
          rw [shift w _ Lw wv.le, Int.cast_add, Int.cast_natCast, Int.cast_natCast, zc]; exact c2
        have old : G c (v - w) z = yz Y n (v - w) z.val := by simp only [hG, cls, ite_eq_left zc]
        rw [e, ← read c c1 c2 w wv.le Lw ((z.val : ℤ) + p) (by
          rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, zc, cn p dvd_rfl, add_zero])
          (by omega) (by omega) (Or.inr wv), old]
        exact low w wv w0 Lw z.val (z.val + p) (by simp) j1 j2 (by omega) (by omega) (by omega)
          (by omega)
      -- the equation at a site of the first diagonal
      have leading : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → ∀ c : ZMod L, c ≠ n → c + v ≠ 0 →
          ∀ z : ZMod Q, (z.val : ZMod L) = c →
          ∑ w ∈ range v, xx X m (m - i) w * (G c (v - w) z - G c (v - w) (z + (i + w : ℕ)))
            = xx X m (m - i) v * (C c - C (c + v)) := by
        intro i im ne c c1 c2 z zc
        obtain ⟨iQ, iQ'⟩ := active i im ne
        have zQ := ZMod.val_lt z
        have Li : L ∣ i := Lp.trans (mem i im ne)
        have j1 : ((z.val : ℤ) : ZMod L) ≠ n := by rw [Int.cast_natCast, zc]; exact c1
        have j2 : (((z.val : ℤ) + v : ℤ) : ZMod L) ≠ 0 := by
          rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, zc]; exact c2
        have E := site basis R rN T (v := v) v1 vr (I := m - i) (j := (z.val : ℤ)) (by omega)
          (by omega) (Nat.dvd_sub Lm Li) (by omega) (by omega) (by omega) (by omega) j1 j2
        rw [show C ((z.val : ℤ) : ZMod L) - C (((z.val : ℤ) + v : ℤ) : ZMod L)
            = C c - C (c + v) by
          rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, zc]] at E
        rw [← E]
        refine sum_congr rfl fun w hw => ?_
        rw [mem_range] at hw
        by_cases x0 : xx X m (m - i) w = 0
        · rw [x0, zero_mul, zero_mul]
        have sh : (z.val : ℤ) + ((m : ℤ) + w - (m - i : ℕ)) = ((z.val + (i + w) : ℕ) : ℤ) := by
          omega
        have Lw : L ∣ w := by
          rw [xx, ite_eq_left (by omega : m - i ≤ m + w),
            show m + w - (m - i) = i + w by omega] at x0
          have := (gridr _ _ (by omega) (by omega) (by omega) x0).2
          exact (Nat.dvd_add_right Li).1 this
        have case : w = 0 ∨ w < v := Or.inr hw
        have a1 := read c c1 c2 w hw.le Lw (z.val : ℤ) (by rw [Int.cast_natCast, zc]) (by omega)
          (by omega) case
        have a2 := read c c1 c2 w hw.le Lw ((z.val + (i + w) : ℕ) : ℤ) (by
          rw [Int.cast_natCast, Nat.cast_add, zc,
            (ZMod.natCast_eq_zero_iff (i + w) L).2 (dvd_add Li Lw), add_zero]) (by omega)
          (by omega) case
        rw [Int.cast_natCast, ZMod.natCast_zmod_val] at a1
        rw [Int.cast_natCast, Nat.cast_add (R := ZMod Q) z.val, ZMod.natCast_zmod_val] at a2
        rw [sh, a1, a2]
      have top : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → xx X m (m - i) v = 0 := by
        intro i im ne
        obtain ⟨c, c1, c2, dc⟩ := exists_class P Lv
        have Li : L ∣ i := Lp.trans (mem i im ne)
        have := mean_class LQ c (range v) (xx X m (m - i)) (fun w => G c (v - w))
          (fun w => ((i + w : ℕ) : ZMod Q)) _ (fun w hw x0 => ⟨supp c _, ?_⟩)
          (leading i im ne c c1 c2)
        · exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 dc)
        rw [mem_range] at hw
        obtain ⟨iQ, iQ'⟩ := active i im ne
        rw [val_cast_class LQ]
        rw [xx, ite_eq_left (by omega : m - i ≤ m + w),
          show m + w - (m - i) = i + w by omega] at x0
        exact (ZMod.natCast_eq_zero_iff _ L).2 (gridr _ _ (by omega) (by omega) (by omega) x0).2
      -- hence a period at each such site
      have site_per : ∀ c : ZMod L, c ≠ n → c + v ≠ 0 → ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 →
          Periodic (G c v) (i : ZMod Q) := by
        intro c c1 c2 i im ne
        obtain ⟨iQ, iQ'⟩ := active i im ne
        have pi := mem i im ne
        have Li : L ∣ i := Lp.trans pi
        have ci : ∀ z : ZMod Q, (((z + (i : ZMod Q)).val : ℕ) : ZMod L) = (z.val : ZMod L) := by
          intro z
          rw [val_add_class LQ, val_cast_class LQ, (ZMod.natCast_eq_zero_iff i L).2 Li, add_zero]
        set d : ZMod Q → HField := fun z => G c v z - G c v (z + i) with hd
        have dper : ∀ z, d (z + i) = d z := by
          intro z
          by_cases zc : (z.val : ZMod L) = c
          swap
          · simp only [hd]
            rw [supp c v z zc, supp c v _ (by rwa [ci]), supp c v _ (by rwa [ci, ci])]
          set e : ZMod Q → HField := fun z =>
            ∑ w ∈ (range v).erase 0, xx X m (m - i) w * (G c (v - w) z - G c (v - w) (z + w))
            with he
          have split : ∀ z : ZMod Q, (z.val : ZMod L) = c →
              xx X m (m - i) 0 * d z + e z = 0 := by
            intro z zc
            have E := leading i im ne c c1 c2 z zc
            rw [top i im ne, zero_mul, ← add_sum_erase _ _ (mem_range.2 (by omega : 0 < v))] at E
            rw [← E]
            congr 1
            refine sum_congr rfl fun w hw => ?_
            rw [mem_erase, mem_range] at hw
            by_cases x0 : xx X m (m - i) w = 0
            · rw [x0, zero_mul, zero_mul]
            have Lw : L ∣ w := by
              rw [xx, ite_eq_left (by omega : m - i ≤ m + w),
                show m + w - (m - i) = i + w by omega] at x0
              exact (Nat.dvd_add_right Li).1 (gridr _ _ (by omega) (by omega) (by omega) x0).2
            have per := Gper c c1 c2 w hw.2 (by omega) Lw
            obtain ⟨k, hk⟩ := pi
            rw [show z + ((i + w : ℕ) : ZMod Q) = z + w + (k : ZMod Q) * (p : ZMod Q) by
              rw [Nat.cast_add, hk, Nat.cast_mul]; ring, per.nat_mul k]
          have eper : e (z + i) = e z := by
            refine sum_congr rfl fun w hw => ?_
            rw [mem_erase, mem_range] at hw
            by_cases x0 : xx X m (m - i) w = 0
            · rw [x0, zero_mul, zero_mul]
            have Lw : L ∣ w := by
              rw [xx, ite_eq_left (by omega : m - i ≤ m + w),
                show m + w - (m - i) = i + w by omega] at x0
              exact (Nat.dvd_add_right Li).1 (gridr _ _ (by omega) (by omega) (by omega) x0).2
            have per := Gper c c1 c2 w hw.2 (by omega) Lw
            obtain ⟨k, hk⟩ := pi
            have ei : (i : ZMod Q) = (k : ZMod Q) * (p : ZMod Q) := by
              rw [hk, Nat.cast_mul, mul_comm]
            rw [ei, add_right_comm, per.nat_mul k, per.nat_mul k]
          have a := split z zc
          have b := split (z + i) (by rwa [ci])
          rw [eper] at b
          have x0 : xx X m (m - i) 0 ≠ 0 := by
            rw [xx, ite_eq_left (by omega : m - i ≤ m + 0), show m + 0 - (m - i) = i by omega,
              dX _ _ (by omega) (by omega) (by omega), h.ent_skew, neg_ne_zero]
            exact ne
          exact mul_left_cancel₀ x0 (by linear_combination b - a)
        intro z
        have all : ∀ k : ℕ, d (z + (k : ZMod Q) * i) = d z := by
          intro k
          induction k with
          | zero => rw [Nat.cast_zero, zero_mul, add_zero]
          | succ k ih =>
            rw [show z + ((k + 1 : ℕ) : ZMod Q) * i = z + (k : ZMod Q) * i + i by
              push_cast; ring, dper, ih]
        have tele : ∑ k ∈ range Q, d (z + (k : ZMod Q) * i) = 0 := by
          have := sum_range_sub' (fun k : ℕ => G c v (z + (k : ZMod Q) * i)) Q
          rw [ZMod.natCast_self, zero_mul, Nat.cast_zero, zero_mul, sub_self] at this
          rw [← this]
          refine sum_congr rfl fun k _ => ?_
          simp only [hd]
          rw [show z + (k : ZMod Q) * i + i = z + ((k + 1 : ℕ) : ZMod Q) * i by push_cast; ring]
        simp only [all, sum_const, card_range, nsmul_eq_mul] at tele
        have := (mul_eq_zero.1 tele).resolve_left (Nat.cast_ne_zero.2 Q0.ne')
        exact (sub_eq_zero.1 this).symm
      -- hence the period `p`
      intro j j1 j2 lo le
      obtain ⟨c, hc⟩ : ∃ c : ZMod L, (j : ZMod L) = c := ⟨_, rfl⟩
      rw [hc] at j1
      have c2 : c + v ≠ 0 := by rwa [Int.cast_add, Int.cast_natCast, hc] at j2
      have per : Periodic (G c v) ((Int.castAddHom (ZMod Q)) p) := by
        refine periodic_of_closure (Int.castAddHom (ZMod Q)) LD.gen fun z hz => ?_
        rw [mem_support, intList] at hz
        split_ifs at hz with z0
        swap
        · exact absurd rfl hz
        obtain ⟨i, rfl⟩ : ∃ i : ℕ, z = i := ⟨z.toNat, by omega⟩
        rw [Int.toNat_natCast, diagList] at hz
        split_ifs at hz with im
        swap
        · exact absurd rfl hz
        change Periodic (G c v) ((i : ℤ) : ZMod Q)
        rw [Int.cast_natCast]
        exact site_per c j1 c2 i im hz
      have cp : ((j + p : ℤ) : ZMod L) = c := by
        rw [Int.cast_add, Int.cast_natCast, cn p dvd_rfl, add_zero, hc]
      have rd : ∀ a : ℤ, (a : ZMod L) = c → -((N - n : ℕ) : ℤ) ≤ a → a ≤ N - v →
          yz Y n v a = G c v (a : ZMod Q) := by
        intro a ac alo ahi
        have := read c j1 c2 0 (Nat.zero_le _) (dvd_zero L) a ac alo (by rwa [Nat.sub_zero])
          (Or.inl rfl)
        rwa [Nat.sub_zero] at this
      rw [rd (j + p) cp (by omega) le, rd j hc lo (by omega), Int.cast_add, Int.cast_natCast]
      have := per (j : ZMod Q)
      simpa using this
  -- the exceptional entry at `u = I`
  suffices main : ∀ I : ℕ, L ∣ I → 0 < I → I ≤ N → xx X m I r = 0 by
    by_cases u0' : u = 0
    · rw [u0', R.rowX]
    have u0 : 0 < u := Nat.pos_of_ne_zero u0'
    have un : u ≤ N := by omega
    have := main u Lu u0 un
    rwa [xx, ite_eq_left (by omega : u ≤ m + r), show m + r - u = v by omega] at this
  have : NeZero p := ⟨p0.ne'⟩
  have m3 : 3 * p ≤ m := by omega
  have Cr : ∀ a : ℕ, (a : ZMod L) = r → ∀ c : ZMod L, c + a = c + r := fun a ha c => by rw [ha]
  set G : ZMod L → ℕ → ZMod p → HField := fun c w z => cls Y n L c p w z with hG
  have supp : ∀ c w z, (z.val : ZMod L) ≠ c → G c w z = 0 := fun c w z ne => ite_eq_right ne
  have read : ∀ c : ZMod L, c ≠ n → c + r ≠ 0 → ∀ w, 1 ≤ w → w ≤ r → (w : ZMod L) = r →
      ∀ j : ℕ, (j : ZMod L) = c → j + w ≤ N → yz Y n w j = G c w (j : ZMod p) := by
    intro c c1 c2 w w1 wr wc j jc le
    have cls' : ((((j : ZMod p)).val : ℕ) : ZMod L) = c := by rw [val_cast_class Lp, jc]
    simp only [hG, cls, ite_eq_left cls', ZMod.val_natCast, Int.natCast_emod]
    have j1 : ((j : ℤ) : ZMod L) ≠ n := by rw [Int.cast_natCast, jc]; exact c1
    have j2 : (((j : ℤ) + w : ℤ) : ZMod L) ≠ 0 := by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, jc, wc]; exact c2
    exact (modred w p p0 (by omega) p dvd_rfl (iterate w p dvd_rfl (period w w1 wr wc)) j j1 j2
      (by omega) (by omega)).symm
  -- the difference of the classes of two grades
  have class_sub : ∀ w < r, L ∣ w → 1 ≤ r - w ∧ r - w ≤ r ∧ ((r - w : ℕ) : ZMod L) = r := by
    intro w wr Lw
    exact ⟨by omega, by omega, by
      rw [Nat.cast_sub wr.le, (ZMod.natCast_eq_zero_iff w L).2 Lw, sub_zero]⟩
  have gridL : ∀ I w, I ≤ N → L ∣ I → w < r → xx X m I w ≠ 0 →
      I ≤ m + w ∧ L ∣ m + w - I ∧ L ∣ w := by
    intro I w IN LI wr ne
    have c : I ≤ m + w := by
      by_contra c
      exact ne (ite_eq_right c)
    rw [xx, ite_eq_left c] at ne
    have d := (gridr _ _ (by omega) (by omega) (by omega) ne).2
    refine ⟨c, d, ?_⟩
    have := dvd_add d LI
    rw [Nat.sub_add_cancel c] at this
    exact (Nat.dvd_add_right Lm).1 this
  -- the equation at a site, read on the cycle of length `p`
  have eqp : ∀ c : ZMod L, c ≠ n → c + r ≠ 0 → ∀ I, L ∣ I → 0 < I → I ≤ N →
      ∀ v, 1 ≤ v → v ≤ r → (v : ZMod L) = r → ∀ z : ZMod p, (z.val : ZMod L) = c → z.val ≤ n →
      z.val + m + v ≤ I + N →
      ∑ w ∈ range v, xx X m I w * (G c (v - w) z - G c (v - w) (z + ((m + w - I : ℕ) : ZMod p)))
        = xx X m I v * (C c - C (c + r)) := by
    intro c c1 c2 I LI I0 IN v v1 vr vc z zc zn le
    by_cases high : m + v < I
    · have z0 : ∀ w ≤ v, xx X m I w = 0 := fun w wv => ite_eq_right (by omega)
      rw [z0 v le_rfl, zero_mul]
      exact sum_eq_zero fun w hw => by rw [z0 w (mem_range.1 hw).le, zero_mul]
    have j1 : ((z.val : ℤ) : ZMod L) ≠ n := by rw [Int.cast_natCast, zc]; exact c1
    have j2 : (((z.val : ℤ) + v : ℤ) : ZMod L) ≠ 0 := by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, zc, vc]; exact c2
    have E := site basis R rN T (v := v) v1 vr (I := I) (j := (z.val : ℤ)) I0 IN LI (by omega)
      (by omega) (by omega) (by omega) j1 j2
    rw [show C ((z.val : ℤ) : ZMod L) - C (((z.val : ℤ) + v : ℤ) : ZMod L) = C c - C (c + r) by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, zc, vc]] at E
    rw [← E]
    refine sum_congr rfl fun w hw => ?_
    rw [mem_range] at hw
    by_cases x0 : xx X m I w = 0
    · rw [x0, zero_mul, zero_mul]
    obtain ⟨Iw, ds, Lw⟩ := gridL I w IN LI (by omega) x0
    have c3 : 1 ≤ v - w ∧ v - w ≤ r ∧ ((v - w : ℕ) : ZMod L) = r :=
      ⟨by omega, by omega, by
        rw [Nat.cast_sub hw.le, (ZMod.natCast_eq_zero_iff w L).2 Lw, sub_zero, vc]⟩
    have a1 := read c c1 c2 (v - w) c3.1 c3.2.1 c3.2.2 z.val zc (by omega)
    have a2 := read c c1 c2 (v - w) c3.1 c3.2.1 c3.2.2 (z.val + (m + w - I)) (by
      rw [Nat.cast_add, zc, (ZMod.natCast_eq_zero_iff _ L).2 ds, add_zero]) (by omega)
    rw [ZMod.natCast_zmod_val] at a1
    rw [Nat.cast_add (R := ZMod p) z.val, ZMod.natCast_zmod_val] at a2
    rw [show (z.val : ℤ) + ((m : ℤ) + w - I) = ((z.val + (m + w - I) : ℕ) : ℤ) by omega, a1, a2]
  obtain ⟨c0, c01, c02, dc⟩ := exists_class P Lr
  -- a site `I ≥ p`
  have big : ∀ I, p ≤ I → I ≤ N → L ∣ I → ∀ v, 1 ≤ v → v ≤ r → (v : ZMod L) = r →
      xx X m I v = 0 := by
    intro I pI IN LI v v1 vr vc
    by_cases high : m + v < I
    · exact ite_eq_right (by omega)
    have := mean_class Lp c0 (range v) (xx X m I) (fun w => G c0 (v - w))
      (fun w => ((m + w - I : ℕ) : ZMod p)) _ (fun w hw x0 => ⟨supp c0 _, ?_⟩)
      (fun z zc => by
        have zp := ZMod.val_lt z
        exact eqp c0 c01 c02 I LI (by omega) IN v v1 vr vc z zc (by omega) (by omega))
    · exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 dc)
    rw [mem_range] at hw
    obtain ⟨-, ds, -⟩ := gridL I w IN LI (by omega) x0
    rw [val_cast_class Lp]
    exact (ZMod.natCast_eq_zero_iff _ L).2 ds
  intro I LI I0 IN
  have rr : (r : ZMod L) = r := rfl
  rcases le_or_gt p I with pI | Ip
  · exact big I pI IN LI r r1 le_rfl rr
  -- a site `I < p`: the earlier lists have period `I`, through the mirror site
  have perI : ∀ c : ZMod L, c ≠ n → c + r ≠ 0 → ∀ w < r, xx X m I w ≠ 0 →
      Periodic (G c (r - w)) (I : ZMod p) := by
    intro c c1 c2 w wr x0
    obtain ⟨Iw, ds, Lw⟩ := gridL I w IN LI wr x0
    set I' : ℕ := m + w - I with hI'
    have pI' : p ≤ I' := by omega
    have I'N : I' ≤ N := by omega
    have mirror : xx X m I' w = -xx X m I w := by
      rw [xx, xx, ite_eq_left (by omega : I' ≤ m + w), ite_eq_left Iw, ← hI',
        show m + w - I' = I by omega, R.skewX]
    set v0 : ℕ := r % L with hv0
    set K : ℕ := r / L with hK
    have rK : v0 + L * K = r := Nat.mod_add_div r L
    have v01 : 1 ≤ v0 := Nat.pos_of_ne_zero fun e => Lr (Nat.dvd_of_mod_eq_zero e)
    have v0L : v0 < L := Nat.mod_lt _ L0
    have grade : ∀ k ≤ K, 1 ≤ v0 + L * k ∧ v0 + L * k ≤ r ∧ ((v0 + L * k : ℕ) : ZMod L) = r := by
      intro k kK
      have := Nat.mul_le_mul_left L kK
      refine ⟨by omega, by omega, ?_⟩
      conv_rhs => rw [← rK]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    set α : ℕ → AddMonoidAlgebra HField (ZMod p) := fun t =>
      xx X m I' (L * t) • (1 - AddMonoidAlgebra.single (-((m + L * t - I' : ℕ) : ZMod p)) 1)
      with hα
    set β : ℕ → AddMonoidAlgebra HField (ZMod p) := fun k =>
      ∑ z : ZMod p, AddMonoidAlgebra.single z (G c (v0 + L * k) z) with hβ
    have βc : ∀ k x, (β k).coeff x = G c (v0 + L * k) x := by
      intro k x
      classical
      simp [hβ, AddMonoidAlgebra.coeff_sum, Finsupp.single_apply, Finsupp.finsetSum_apply]
    have term : ∀ t k x, (α t * β k).coeff x = xx X m I' (L * t)
        * (G c (v0 + L * k) x - G c (v0 + L * k) (x + ((m + L * t - I' : ℕ) : ZMod p))) := by
      intro t k x
      rw [hα]
      dsimp only
      rw [coeff_diff, βc, βc]
    have LI' : L ∣ I' := ds
    have conv : ∀ k ≤ K, ∑ t ∈ range (k + 1), α t * β (k - t) = 0 := by
      intro k kK
      obtain ⟨g1, gr, gc⟩ := grade k kK
      apply AddMonoidAlgebra.coeff_injective
      ext x
      rw [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.finsetSum_apply,
        Finsupp.zero_apply]
      simp only [term]
      by_cases xc : (x.val : ZMod L) = c
      swap
      · refine sum_eq_zero fun t _ => ?_
        by_cases x0' : xx X m I' (L * t) = 0
        · rw [x0', zero_mul]
        have : L ∣ m + L * t - I' := by
          have : I' ≤ m + L * t := by
            by_contra c'
            exact x0' (ite_eq_right c')
          exact Nat.dvd_sub (dvd_add Lm (dvd_mul_right _ _)) LI'
        rw [supp c _ _ xc, supp c _ _, sub_zero, mul_zero]
        rwa [val_add_class Lp, val_cast_class Lp, (ZMod.natCast_eq_zero_iff _ L).2 this,
          add_zero]
      have xp := ZMod.val_lt x
      have E := eqp c c1 c2 I' LI' (by omega) I'N _ g1 gr gc x xc (by omega) (by omega)
      rw [big I' pI' I'N LI' _ g1 gr gc, zero_mul] at E
      rw [← E]
      -- only the costs on `L ℤ` contribute
      symm
      refine (sum_subset (s₁ := (range (k + 1)).image fun t => L * t)
        (s₂ := range (v0 + L * k)) (fun w' hw' => ?_) (fun w' hw' nw => ?_)).symm.trans ?_
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hw'
        rw [mem_range] at ht ⊢
        have := Nat.mul_le_mul_left L (Nat.lt_succ_iff.1 ht)
        omega
      · rw [mem_range] at hw'
        by_cases x0' : xx X m I' w' = 0
        · rw [x0', zero_mul]
        refine absurd (mem_image.2 ?_) nw
        obtain ⟨-, -, t, rfl⟩ := gridL I' w' I'N LI' (by omega) x0'
        refine ⟨t, mem_range.2 ?_, rfl⟩
        by_contra c'
        have := Nat.mul_le_mul_left L (show k + 1 ≤ t by omega)
        rw [Nat.mul_add, mul_one] at this
        omega
      · rw [sum_image fun a _ b _ e => Nat.eq_of_mul_eq_mul_left L0 e]
        refine sum_congr rfl fun t ht => ?_
        rw [mem_range] at ht
        have : v0 + L * k - L * t = v0 + L * (k - t) := by
          have := Nat.mul_le_mul_left L (Nat.lt_succ_iff.1 ht)
          rw [Nat.mul_sub]
          omega
        rw [this]
    obtain ⟨t, ht⟩ := Lw
    have tK : t ≤ K := by
      by_contra c'
      have := Nat.mul_le_mul_left L (show K + 1 ≤ t by omega)
      rw [Nat.mul_add, mul_one] at this
      omega
    have zero := mul_eq_zero_of_conv α β K conv t (K - t) (by omega)
    have low : v0 + L * (K - t) = r - w := by
      have := Nat.mul_le_mul_left L tK
      rw [Nat.mul_sub]
      omega
    intro x
    have := congrArg (fun a : AddMonoidAlgebra HField (ZMod p) => a.coeff x) zero
    simp only [term, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    rw [low, ← ht, show m + w - I' = I by omega, mirror] at this
    have := (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 x0)
    exact (sub_eq_zero.1 this).symm
  -- the mean over `gcd (p, I)`
  set g : ℕ := Nat.gcd p I with hg
  have g0 : 0 < g := Nat.gcd_pos_of_pos_left _ p0
  have : NeZero g := ⟨g0.ne'⟩
  have gp : g ∣ p := Nat.gcd_dvd_left _ _
  have gI : g ≤ I := Nat.le_of_dvd I0 (Nat.gcd_dvd_right _ _)
  have Lg : L ∣ g := Nat.dvd_gcd Lp LI
  have gper : ∀ f : ZMod p → HField, Periodic f (I : ZMod p) → Periodic f (g : ZMod p) := by
    intro f hf
    have e : (g : ZMod p) = Nat.gcdB p I • (I : ZMod p) := by
      have := congrArg (fun z : ℤ => (z : ZMod p)) (Nat.gcd_eq_gcd_ab p I)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        zero_add] at this
      rw [hg, this, zsmul_eq_mul, mul_comm]
    rw [e]
    exact hf.zsmul _
  set H : ℕ → ZMod g → HField := fun w z => G c0 (r - w) (z.val : ZMod p) with hH
  have readH : ∀ w < r, xx X m I w ≠ 0 → ∀ a : ℕ,
      G c0 (r - w) (a : ZMod p) = H w (a : ZMod g) := by
    intro w wr x0 a
    have per := gper _ (perI c0 c01 c02 w wr x0)
    have e : (a : ZMod p) = ((a % g : ℕ) : ZMod p) + ((a / g : ℕ) : ZMod p) * g := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div']
    simp only [hH, ZMod.val_natCast]
    rw [e]
    exact per.nat_mul _ _
  have Hsupp : ∀ w < r, xx X m I w ≠ 0 → ∀ z : ZMod g, (z.val : ZMod L) ≠ c0 → H w z = 0 := by
    intro w _ _ z ne
    refine supp c0 _ _ ?_
    rwa [val_cast_class Lp]
  have final := mean_class Lg c0 (range r) (xx X m I) H
    (fun w => ((m + w - I : ℕ) : ZMod g)) (xx X m I r * (C c0 - C (c0 + r)))
    (fun w hw x0 => ?_) (fun z zc => ?_)
  · exact (mul_eq_zero.1 final).resolve_right (sub_ne_zero.2 dc)
  · rw [mem_range] at hw
    obtain ⟨-, ds, -⟩ := gridL I w IN LI hw x0
    exact ⟨Hsupp w hw x0, by rw [val_cast_class Lg]; exact (ZMod.natCast_eq_zero_iff _ L).2 ds⟩
  have zg := ZMod.val_lt z
  have zp : z.val < p := lt_of_lt_of_le zg (Nat.le_of_dvd p0 gp)
  have zz : ((z.val : ZMod p)).val = z.val := ZMod.val_cast_of_lt zp
  by_cases high : m + r < I
  · have z0 : ∀ w ≤ r, xx X m I w = 0 := fun w wr => ite_eq_right (by omega)
    rw [z0 r le_rfl, zero_mul]
    exact sum_eq_zero fun w hw => by rw [z0 w (mem_range.1 hw).le, zero_mul]
  have E := eqp c0 c01 c02 I LI I0 IN r r1 le_rfl rr (z.val : ZMod p) (by rw [zz, zc])
    (by rw [zz]; omega) (by rw [zz]; omega)
  rw [← E]
  refine sum_congr rfl fun w hw => ?_
  rw [mem_range] at hw
  by_cases x0 : xx X m I w = 0
  · rw [x0, zero_mul, zero_mul]
  have a1 := readH w hw x0 z.val
  have a2 := readH w hw x0 (z.val + (m + w - I))
  rw [ZMod.natCast_zmod_val] at a1
  rw [Nat.cast_add z.val, Nat.cast_add z.val, ZMod.natCast_zmod_val] at a2
  rw [a1, a2]

/-- The local clearing in the general two-box setting. -/
theorem clear_grade_local {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (S : Setting h m n Q t D q₀ p l W) {X Xbase Y : ℕ → ℕ → HField}
    {L : ℕ} [NeZero L] {C : ZMod L → HField} {r : ℕ}
    (basis : Basis N m n L l p Xbase Y C W) (R : LocalControl N m n r X Y)
    (dX : ∀ i j, i ≤ N → j ≤ N → i + j = m → X i j = ent h.xM i j)
    (normalized : ∀ w, 1 ≤ w → w ≤ r → ¬p ∣ w → X (m - Q) (Q + w) = 0)
    (r1 : 1 ≤ r) (rN : r ≤ N - m)
    (gridr : Grid N L (m + r) X)
    (offr : ∀ u v, u + v = m + r → ¬L ∣ u → ¬L ∣ v → X u v = 0) :
    Grid N L (m + r + 1) X :=
  clear_grade_stop S.stopSetting basis R dX normalized r1 rN gridr offr

/-- **The clearing of earlier products**, on the larger box. -/
theorem clear_grade {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (S : Setting h m n Q t D q₀ p l W) {X Y : ℕ → ℕ → HField}
    (pre : Prepared h m Q p X Y) {L : ℕ} [NeZero L] {C : ZMod L → HField}
    (St : Stage N m n t q₀ l L X Y C) {r : ℕ} (r1 : 1 ≤ r) (rN : r ≤ N - m)
    (gridr : Grid N L (m + r) X)
    (offr : ∀ u v, u + v = m + r → ¬L ∣ u → ¬L ∣ v → X u v = 0) :
    Grid N L (m + r + 1) X := by
  obtain ⟨R, dX, -⟩ := reduced_of_changed h S.entry.vX S.entry.vY pre.1
  exact clear_grade_local S (basis_of S pre St) (R.localControl r) dX
    (fun w w1 wr off => pre.2 w w1 off (by omega)) r1 rN gridr offr

/-- **`GridStepStatement`** holds. -/
theorem gridStep : GridStepStatement := by
  intro F B N m n Q t D q₀ p l W h S X Y pre L _ C St r r1 rH gridr offr
  have := S.le
  exact clear_grade S pre St r1 (by omega) gridr offr

/-- **`prop:two-boxes` from the two remaining steps.** -/
theorem twoBoxes_of_centre (E : CentreStatement) (T : LargerBoxStatement) : TwoBoxesStatement :=
  twoBoxes_of gridStep E T

end SkewExistenceAyb.Boxes
