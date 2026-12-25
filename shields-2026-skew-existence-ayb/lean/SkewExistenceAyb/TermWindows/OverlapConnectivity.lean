/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapDonors
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# The regular classes of `C^s` at `H < t`

The connectivity argument after `eq:singular-old` in `subsec:later-measure`.

* `const_off_vertex` : a list on `ℤ/M` preserved along the edges of a generating step set which
  miss one vertex `w` is constant off `w`;
* `Cycle.class_constant` : `C^s` is constant on each regular class of the whole interval
  `-e ≤ y ≤ n - H - β + e`;
* `classes_witness` : all premises on the tables of `signed_witness`.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal

/-- **A cycle with one vertex deleted.**  If `S` generates `ℤ/M` and `f` is preserved along every
step of `S` between two vertices other than `w`, then `f` is constant off `w`.  A connected finite
graph has a noncut vertex, and on `ℤ/M` all vertices are equivalent under translation. -/
theorem const_off_vertex {M : ℕ} [NeZero M] [Nontrivial (ZMod M)] {α : Type*}
    {S : Set (ZMod M)} (gen : AddSubgroup.closure S = ⊤) (f : ZMod M → α) (w : ZMod M)
    (edge : ∀ x y, x ≠ w → y ≠ w → y - x ∈ S → f x = f y) (x y : ZMod M) (xw : x ≠ w)
    (yw : y ≠ w) : f x = f y := by
  set G := SimpleGraph.circulantGraph S with hG
  have step : ∀ z, ∀ a ∈ S, G.connectedComponentMk (z + a) = G.connectedComponentMk z := by
    intro z a ha
    by_cases c : z + a = z
    · rw [c]
    refine SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_)
    refine ⟨c, Or.inl ?_⟩
    change z + a - z ∈ S
    rwa [add_sub_cancel_left]
  have conn : G.Connected :=
    ⟨fun a b => SimpleGraph.ConnectedComponent.exact
      (eq_of_closure_eq_top_of_add_invariant (f := G.connectedComponentMk) gen
        (fun a ha z => step z a ha) a b)⟩
  obtain ⟨v, hv⟩ := conn.exists_connected_induce_compl_singleton_of_finite_nontrivial
  -- translate the noncut vertex to `w`
  set c : ZMod M := v - w with hc
  have back : ∀ a : ({v}ᶜ : Set (ZMod M)), (a : ZMod M) - c ≠ w := fun a h =>
    a.2 (by
      rw [Set.mem_singleton_iff]
      linear_combination h)
  have walk : ∀ a b : ({v}ᶜ : Set (ZMod M)), (G.induce {v}ᶜ).Walk a b →
      f ((a : ZMod M) - c) = f ((b : ZMod M) - c) := by
    intro a b q
    induction q with
    | nil => rfl
    | @cons a b d h _ ih =>
      refine Eq.trans ?_ ih
      have h' : G.Adj a b := h
      rcases h'.2 with h1 | h1
      · refine (edge _ _ (back b) (back a) ?_).symm
        rwa [show (a : ZMod M) - c - (b - c) = a - b by ring]
      · refine edge _ _ (back a) (back b) ?_
        rwa [show (b : ZMod M) - c - (a - c) = b - a by ring]
  have move : ∀ z : ZMod M, z ≠ w → z + c ∈ ({v}ᶜ : Set (ZMod M)) := fun z zw h => zw (by
    rw [Set.mem_singleton_iff] at h
    linear_combination h)
  obtain ⟨q⟩ := hv.preconnected ⟨x + c, move x xw⟩ ⟨y + c, move y yw⟩
  simpa only [add_sub_cancel_right] using walk _ _ q

namespace Cycle

variable {K : Type*} [Field K] [CharZero K] {X Y : ℕ → ℕ → K} {n e H δ d t p L Q s γ : ℕ}
  {f : ZMod d → K} {F : ZMod L → K}

/-- **The regular classes of `C^s`.**  For `r ∈ [-e, p - e)` off `H` and `-s`, the values at
`r + v p` in the whole interval `≤ n - H - β + e` agree.  The inputs are the generation of the
older cycle of length `M = (n - H) / p` by its active steps, and the fitted active shifts. -/
theorem class_constant (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (hs : s = H - δ + γ) (st : s ≤ t + e) (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ)
    (anchor : tabX X n H s (H + Q) = tabX X n H s H)
    (gen : AddSubgroup.closure {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧
      X (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod ((n - H) / p)) = z} = ⊤)
    {r : ℤ} (r0 : -(e : ℤ) ≤ r) (r1 : r < (p : ℤ) - e) (oH : ¬(p : ℤ) ∣ r - H)
    (os : ¬(p : ℤ) ∣ r + (s : ℤ)) (v : ℕ) (hv : r + v * p ≤ (n : ℤ) - H - (γ - δ) + e) :
    tabC Y n s (r + v * p) = tabC Y n s r := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have p0 : 0 < p := by omega
  set M : ℕ := (n - H) / p with hM
  have Mp : M * p = n - H := Nat.div_mul_cancel S.p_m
  have M3 : 3 ≤ M := (Nat.le_div_iff_mul_le p0).2 (by omega)
  have : NeZero M := ⟨by omega⟩
  have : Fact (1 < M) := ⟨by omega⟩
  have mZ : (n : ℤ) - H = M * p := by
    have h : ((M * p : ℕ) : ℤ) = ((n - H : ℕ) : ℤ) := by rw [Mp]
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h
    exact h.symm
  have fits : ∀ k < M, k * p + p ≤ n - H := fun k hk => by
    have := Nat.mul_le_mul_right p (show k + 1 ≤ M from hk)
    rwa [add_mul, one_mul, Mp] at this
  set V : ℕ → K := fun v => tabC Y n s (r + v * p) with hV
  -- active sites are closed under `i ↦ M - i`
  have flip : ∀ i < M, X (n - H - i * p) (i * p) ≠ 0 →
      0 < i ∧ X (n - H - (M - i) * p) ((M - i) * p) ≠ 0 := by
    intro i iM ai
    have i0 : 0 < i := Nat.pos_of_ne_zero fun c => ai (by
      rw [c, zero_mul, Nat.sub_zero, S.X_zero])
    have h1 := fits i iM
    have e1 : (M - i) * p = n - H - i * p := by rw [Nat.sub_mul, Mp]
    refine ⟨i0, ?_⟩
    rw [e1, show n - H - (n - H - i * p) = i * p by omega, S.band.X_skew]
    exact neg_ne_zero.2 ai
  -- a fitted active shift preserves the value between its two ends
  have shift : ∀ a k : ℕ, 0 < k → k < M → X (n - H - k * p) (k * p) ≠ 0 →
      r + ((a + k : ℕ) : ℤ) * p ≤ (n : ℤ) - H - (γ - δ) + e → V (a + k) = V a := by
    intro a k k0 kM ak hfit
    have h1 := fits k kM
    have kp : 0 < k * p := Nat.mul_pos k0 p0
    have active : tabX X n H 0 (H + (k * p : ℕ)) ≠ 0 := by
      have e1 : tabX X n H 0 (H + (k * p : ℕ)) = X (n - H - k * p) (k * p) := by
        unfold tabX zent
        rw [ite_eq_left (by omega)]
        congr 1 <;> omega
      rwa [e1]
    have pa : (p : ℤ) ∣ (a : ℤ) * p := dvd_mul_left _ _
    have a0 : 0 ≤ (a : ℤ) * p := by positivity
    have split : r + ((a + k : ℕ) : ℤ) * p = r + a * p + (k * p : ℕ) := by push_cast; ring
    have h := S.active_shift T hs st ne E anchor (x := k * p) kp (dvd_mul_left _ _) h1 active
      (j := r + a * p) (by omega) (by rw [split] at hfit; omega)
      (fun c => oH (by
        have h := c.sub pa
        rwa [show r + (a : ℤ) * p - H - a * p = r - H by ring] at h))
      (fun c => os (by
        have h := c.sub pa
        rwa [show r + (a : ℤ) * p + s - a * p = r + s by ring] at h))
    change tabC Y n s (r + ((a + k : ℕ) : ℤ) * p) = tabC Y n s (r + (a : ℤ) * p)
    rw [split]
    exact h
  have low : ∀ a : ℕ, a + 2 ≤ M → r + (a : ℤ) * p ≤ (n : ℤ) - H - (γ - δ) + e := by
    intro a ha
    have h1 : ((a : ℤ) + 2) * p ≤ M * p :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
    rw [add_mul] at h1
    omega
  -- the cycle with its last vertex deleted
  set w : ZMod M := ((M - 1 : ℕ) : ZMod M) with hw
  have val_lt : ∀ x : ZMod M, x ≠ w → x.val + 2 ≤ M := by
    intro x xw
    have h1 := x.val_lt
    by_contra c
    refine xw ?_
    rw [hw, ← ZMod.natCast_zmod_val x, show x.val = M - 1 by omega]
  have edge : ∀ x y : ZMod M, x ≠ w → y ≠ w →
      y - x ∈ {z : ZMod M | ∃ i, i < M ∧ X (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod M) = z} →
      V x.val = V y.val := by
    rintro x y xw yw ⟨i, iM, ai, hi⟩
    have xv := val_lt x xw
    have yv := val_lt y yw
    have cast : ((x.val + i : ℕ) : ZMod M) = y := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, hi, add_sub_cancel]
    have yval : y.val = (x.val + i) % M := by rw [← cast, ZMod.val_natCast]
    obtain ⟨i0, ai'⟩ := flip i iM ai
    rcases lt_or_ge (x.val + i) M with c | c
    · rw [Nat.mod_eq_of_lt c] at yval
      rw [yval]
      exact (shift x.val i i0 iM ai (by rw [← yval]; exact low _ yv)).symm
    · rw [Nat.mod_eq_sub_mod c, Nat.mod_eq_of_lt (by omega)] at yval
      have e1 : y.val + (M - i) = x.val := by omega
      rw [← e1]
      exact shift y.val (M - i) (by omega) (by omega) ai' (by rw [e1]; exact low _ xv)
  have zero_ne : (0 : ZMod M) ≠ w := fun c => by
    have h := congrArg ZMod.val c
    rw [ZMod.val_zero, hw, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at h
    omega
  have inner : ∀ a : ℕ, a + 2 ≤ M → V a = V 0 := by
    intro a ha
    have av : (a : ZMod M).val = a := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have aw : (a : ZMod M) ≠ w := fun c => by
      have h := congrArg ZMod.val c
      rw [av, hw, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at h
      omega
    have h := const_off_vertex gen (fun z => V z.val) w edge _ _ aw zero_ne
    simpa only [av, ZMod.val_zero] using h
  change V v = tabC Y n s r
  rw [show tabC Y n s r = V 0 by simp only [hV, Nat.cast_zero, zero_mul, add_zero]]
  by_cases hi : v + 2 ≤ M
  · exact inner v hi
  -- the extra vertices have an incoming step
  have vM : v ≤ M := by
    by_contra c
    have h1 : ((M : ℤ) + 1) * p ≤ v * p :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show M + 1 ≤ v by omega)) (by positivity)
    rw [add_mul, one_mul] at h1
    omega
  have some : ∃ i, i < M ∧ X (n - H - i * p) (i * p) ≠ 0 := by
    by_contra c
    have empty : {z : ZMod M | ∃ i, i < M ∧ X (n - H - i * p) (i * p) ≠ 0
        ∧ (i : ZMod M) = z} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z ⟨i, iM, ai, _⟩ => c ⟨i, iM, ai⟩
    rw [empty, AddSubgroup.closure_empty] at gen
    have h1 : (1 : ZMod M) ∈ (⊥ : AddSubgroup (ZMod M)) := gen ▸ AddSubgroup.mem_top _
    exact one_ne_zero (AddSubgroup.mem_bot.1 h1)
  obtain ⟨i, iM, ai⟩ := some
  obtain ⟨i0, ai'⟩ := flip i iM ai
  obtain ⟨k, k2, kM, ak⟩ : ∃ k, 2 ≤ k ∧ k < M ∧ X (n - H - k * p) (k * p) ≠ 0 := by
    rcases le_or_gt 2 i with c | c
    · exact ⟨i, c, iM, ai⟩
    · exact ⟨M - i, by omega, by omega, ai'⟩
  have e1 : v - k + k = v := by omega
  have h := shift (v - k) k (by omega) kM ak (by rw [e1]; exact hv)
  rw [e1] at h
  rw [h]
  exact inner _ (by omega)

/-- **Constancy on a regular class**: two positions of `[-e, n - H - β + e]` with the same residue
modulo `p`, off `H` and `-s`, carry the same value of `C^s`. -/
theorem class_eq (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (hs : s = H - δ + γ) (st : s ≤ t + e) (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ)
    (anchor : tabX X n H s (H + Q) = tabX X n H s H)
    (gen : AddSubgroup.closure {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧
      X (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod ((n - H) / p)) = z} = ⊤)
    {y z : ℤ} (y0 : -(e : ℤ) ≤ y) (y1 : y ≤ (n : ℤ) - H - (γ - δ) + e) (z0 : -(e : ℤ) ≤ z)
    (z1 : z ≤ (n : ℤ) - H - (γ - δ) + e) (yz : (p : ℤ) ∣ y - z) (oH : ¬(p : ℤ) ∣ y - H)
    (os : ¬(p : ℤ) ∣ y + (s : ℤ)) : tabC Y n s y = tabC Y n s z := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have p0 : (0 : ℤ) < p := by omega
  set r : ℤ := (y + e) % p - e with hr
  have r0 := Int.emod_nonneg (y + e) p0.ne'
  have rp := Int.emod_lt_of_pos (y + e) p0
  have ry : (p : ℤ) ∣ y - r := by
    rw [hr, show y - ((y + e) % (p : ℤ) - e) = (y + e) - (y + e) % (p : ℤ) by ring]
    exact Int.dvd_self_sub_emod
  have value : ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ (n : ℤ) - H - (γ - δ) + e → (p : ℤ) ∣ x - r →
      tabC Y n s x = tabC Y n s r := by
    intro x x0 x1 ⟨k, hk⟩
    have k0 : 0 ≤ k := by
      by_contra c
      have : (p : ℤ) * k ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) p0.le
      omega
    have ex : r + (k.toNat : ℕ) * (p : ℤ) = x := by
      rw [Int.toNat_of_nonneg k0, mul_comm]
      omega
    rw [← ex]
    refine S.class_constant T hs st ne E anchor gen (by omega) (by omega) (fun c => oH ?_)
      (fun c => os ?_) _ (by rw [ex]; exact x1)
    · have h := c.add ry
      rwa [show r - (H : ℤ) + (y - r) = y - H by ring] at h
    · have h := c.add ry
      rwa [show r + (s : ℤ) + (y - r) = y + s by ring] at h
  have rz : (p : ℤ) ∣ z - r := by
    have h := ry.sub yz
    rwa [show y - r - (y - z) = z - r by ring] at h
  rw [value y y0 y1 ry, value z z0 z1 rz]

end Cycle

open SignedWitness in
/-- **Non-vacuity**: at `s = 6 > R = 5`, on the postcomposed tables of `signed_witness`, the class
of `0` is constant up to the extra vertex `60`. -/
theorem classes_witness : ∃ Y' : ℕ → ℕ → ℚ, tabC Y' 65 6 60 = tabC Y' 65 6 0 := by
  obtain ⟨X', Y', S', T', E', older, -, anchor, -⟩ := cycle_witness.anchored sites_witness
    (s := 6) (γ := 1) (by omega) Nat.one_pos (by omega) (by omega) regular_witness.1
  have gen : AddSubgroup.closure {z : ZMod ((65 - 5) / 20) | ∃ i, i < (65 - 5) / 20 ∧
      X' (65 - 5 - i * 20) (i * 20) ≠ 0 ∧ (i : ZMod ((65 - 5) / 20)) = z} = ⊤ := by
    have e1 : tabX X' 65 5 0 (5 + (20 : ℕ)) = X' (65 - 5 - 1 * 20) (1 * 20) := by
      unfold tabX zent
      rfl
    have e2 : tabX X 65 5 0 (5 + (20 : ℕ)) = X (65 - 5 - 20) 20 := by
      unfold tabX zent
      rfl
    have act : X' (65 - 5 - 1 * 20) (1 * 20) ≠ 0 := by
      rw [← e1, older 0 (by omega), e2]
      exact sites_witness.lead
    have gen3 : AddSubgroup.closure {z : ZMod 3 | ∃ i, i < 3 ∧
        X' (65 - 5 - i * 20) (i * 20) ≠ 0 ∧ (i : ZMod 3) = z} = ⊤ := by
      have one : (1 : ZMod 3) ∈ AddSubgroup.closure {z : ZMod 3 | ∃ i, i < 3 ∧
          X' (65 - 5 - i * 20) (i * 20) ≠ 0 ∧ (i : ZMod 3) = z} :=
        AddSubgroup.subset_closure ⟨1, by omega, act, Nat.cast_one⟩
      refine eq_top_iff.2 fun z _ => ?_
      have e : z.val • (1 : ZMod 3) = z := by rw [nsmul_one, ZMod.natCast_zmod_val]
      exact e ▸ AddSubgroup.nsmul_mem _ one z.val
    exact gen3
  have h := S'.class_constant T' (s := 6) (γ := 1) (by omega) (by omega) (by omega) E' anchor gen
    (r := 0) (by omega) (by omega) (by omega) (by omega) 3 (by omega)
  exact ⟨Y', by simpa using h⟩

end SkewExistenceAyb.TermWindows
