/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.CutTerms
import SkewExistenceAyb.Slab.Passage

/-!
# Separated heads

`lem:short-slab` assumes that the heads `[ib, ib + c]` are separated by actual cuts and have the
two ordered end bounds.  Here these assumptions, on the words, give the hypotheses of the two
steps which use them.

* `HeadCuts`: the cuts before and after every head.  `two_domain_identity_of_heads` and
  `rowPlacementTwo_of_heads`: for `b ≤ t < T + b` the fixed terms vanish.
* `LiesBelow`: a stretch of a word lies below the initial stretch of the root.  `passage_of_heads`
  is the passage through a head for two words.
-/

namespace SkewExistenceAyb.Slab

open SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing SkewRestorationClock.Words Finset

/-! ## Cuts around the heads -/

/-- **Separated heads**: a word of span `l ≡ c (mod b)` with a cut before every head after the
first and after every head before the last. -/
structure HeadCuts (F : Diagram) (l b c : ℕ) : Prop where
  form : ∃ m, l = m * b + c
  before : ∀ i, 1 ≤ i → i * b + c ≤ l → IsCut F (i * b - 1)
  after : ∀ i, i * b + c < l → IsCut F (i * b + c)

/-- The two cuts crossed by the fixed arms: before the head at `b`, and after the last head but
one, at distance `b` from the closing. -/
theorem HeadCuts.fixed {F : Diagram} {l b c : ℕ} (H : HeadCuts F l b c) (hb : 0 < b)
    (hl : b + c ≤ l) : IsCut F (b - 1) ∧ IsCut F (l - b) := by
  obtain ⟨m, hm⟩ := H.form
  refine ⟨by simpa using H.before 1 le_rfl (by omega), ?_⟩
  cases m with
  | zero => omega
  | succ m =>
    have e : l - b = m * b + c := by rw [hm, Nat.succ_mul]; omega
    rw [e]
    exact H.after m (by omega)

variable {F G F' G' : Diagram} {l l' n e b c : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- **The ordered difference of two slab words** at adjusted length `b ≤ t < T + b` (`T > e`):
the derivative, the quadratic terms, the weights and the fixed terms are discharged. -/
theorem two_domain_identity_of_heads (H : HeadCuts F l b c) (H' : HeadCuts F' l' b c)
    (hb : 0 < b) (units : CommonUnits h.left h'.left n) {x₁ x₂ : ℤ}
    {T t I₁ I₂ J₁ J₂ U L : ℕ} (heT : e < T) (hbt : b ≤ t) (htT : t < T + b) (hlc : b + c ≤ l)
    (hlc' : b + c ≤ l')
    (hI₁ : (I₁ : ℤ) = x₁ + t - e) (hI₂ : (I₂ : ℤ) = x₂ + t - e) (hJ₁ : (J₁ : ℤ) = x₁ + T)
    (hJ₂ : (J₂ : ℤ) = x₂ + T) (hIl₁ : I₁ ≤ l) (hIl₂ : I₂ ≤ l') (hJl₁ : J₁ ≤ l)
    (hJl₂ : J₂ ≤ l') (htl : t ≤ l) (htl' : t ≤ l') (hL : L ≤ l) (hL' : L ≤ l')
    (hLn : L ≤ t + n) (hU : e + l < U) (hU' : e + l' < U)
    (harmI : ∀ u < U, (h.board e hreach).arm u I₁ = (h'.board e hreach').arm u I₂)
    (harmT : ∀ u < U, (h.board e hreach).arm u (l - t) = (h'.board e hreach').arm u (l' - t))
    (harmJ : ∀ u < U,
      (h.board e hreach).arm u (l - J₁) = (h'.board e hreach').arm u (l' - J₂))
    (hV : ∀ m : ℕ, L ≤ m → dh m.toPNat' (SkewExistenceAyb.ent h.xM I₁ (l - J₁)) = 0) :
    let B := h.board e hreach
    let B' := h'.board e hreach'
    ∑ u ∈ range U,
      ((B.arm u I₁ + B.arm u (l - t)) * (B.ent (x₁ - u) J₁ - B'.ent (x₂ - u) J₂)
        - (B.arm u (l - J₁) + B.arm u (l - t))
          * (B.ent I₁ ((J₁ : ℤ) + t - e + u) - B'.ent I₂ ((J₂ : ℤ) + t - e + u))) = 0 :=
  two_domain_identity_of_cuts units heT (H.fixed hb hlc).1 (H'.fixed hb hlc').1
    (p := b - 1) (q := b) (by omega) (by omega) (H.fixed hb hlc).2 (H'.fixed hb hlc').2 htT hbt
    hI₁ hI₂ hJ₁ hJ₂ hIl₁ hIl₂ hJl₁ hJl₂ htl htl' hL hL' hLn hU hU' harmI harmT harmJ hV

/-- **The `RowPlacementTwo` of two slab words** at adjusted length `b' ≤ t < T + b'`, where `b'`
is the pitch.  What remains: the lists, the letter bound and the two tails. -/
theorem rowPlacementTwo_of_heads [NeZero b] (H : HeadCuts F l b c) (H' : HeadCuts F' l' b c)
    (units : CommonUnits h.left h'.left n)
    {Q : ℕ → ZMod b → HField} {ρ k : ℕ} {X r : ZMod b} {x₁ x₂ : ℤ}
    {T t I₁ I₂ J₁ J₂ U L : ℕ} (heT : e < T) (hbt : b ≤ t) (htT : t < T + b) (hlc : b + c ≤ l)
    (hlc' : b + c ≤ l')
    (hI₁ : (I₁ : ℤ) = x₁ + t - e) (hI₂ : (I₂ : ℤ) = x₂ + t - e) (hJ₁ : (J₁ : ℤ) = x₁ + T)
    (hJ₂ : (J₂ : ℤ) = x₂ + T) (hIl₁ : I₁ ≤ l) (hIl₂ : I₂ ≤ l') (hJl₁ : J₁ ≤ l)
    (hJl₂ : J₂ ≤ l') (htl : t ≤ l) (htl' : t ≤ l') (hL : L ≤ l) (hL' : L ≤ l')
    (hLn : L ≤ t + n) (hbU : b ≤ U) (hkU : k < U) (hU : e + l < U) (hU' : e + l' < U)
    (harmI : ∀ u < U, (h.board e hreach).arm u I₁ = (h'.board e hreach').arm u I₂)
    (harmT : ∀ u < U, (h.board e hreach).arm u (l - t) = (h'.board e hreach').arm u (l' - t))
    (harmJ : ∀ u < U,
      (h.board e hreach).arm u (l - J₁) = (h'.board e hreach').arm u (l' - J₂))
    (hV : ∀ m : ℕ, L ≤ m → dh m.toPNat' (SkewExistenceAyb.ent h.xM I₁ (l - J₁)) = 0)
    (start : ∀ u < U, (h.board e hreach).arm u I₁ = Q u (r + (X + k - u)))
    (col : ∀ u < U, (h.board e hreach).arm u (l - t) = -Q u r)
    (fin : ∀ u < U, (h.board e hreach).arm u (l - J₁) = -Q u (X + ρ - e))
    (ztail : ∀ u < U, b ≤ u →
      ((h.board e hreach).ent (x₁ - u) J₁ - (h'.board e hreach').ent (x₂ - u) J₂)
        * (Q u (r + (X + k - u)) - Q u r) = 0)
    (mtail : ∀ u < U, k < u →
      ((h.board e hreach).ent I₁ ((J₁ : ℤ) + t - e + u)
        - (h'.board e hreach').ent I₂ ((J₂ : ℤ) + t - e + u))
        * (Q u (X + ρ - e) + Q u r) = 0) :
    RowPlacementTwo e Q ρ k X r
      (fun u => (h.board e hreach).ent (x₁ - u) J₁ - (h'.board e hreach').ent (x₂ - u) J₂)
      (fun u => (h.board e hreach).ent I₁ ((J₁ : ℤ) + t - e + u)
        - (h'.board e hreach').ent I₂ ((J₂ : ℤ) + t - e + u)) := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  exact rowPlacementTwo_of_cuts units heT (H.fixed hb hlc).1 (H'.fixed hb hlc').1
    (p := b - 1) (q := b) (by omega) (by omega) (H.fixed hb hlc).2 (H'.fixed hb hlc').2 htT hbt
    hI₁ hI₂ hJ₁ hJ₂ hIl₁ hIl₂ hJl₁ hJl₂ htl htl' hL hL' hLn hbU hkU hU hU' harmI harmT harmJ
    hV start col fin ztail mtail

/-! ## The passage through a head, from the words -/

/-- The stretch of `F` of length `m` from the position `G` **lies below** the initial stretch of
the root `R`: no further input, and every proper test of the root is one of `F`. -/
structure LiesBelow (R F : Diagram) (G m : ℕ) : Prop where
  inputs : ∀ k < m, G + k ∈ boundaryY F → k ∈ boundaryY R
  tests : ∀ k < m, k ∈ boundaryX R → k ≠ span R →
    G + k ∈ boundaryX F ∧ G + k ≠ span F

/-- A head with the two ordered bounds against the first head, followed by the beginning of the
first slab, lies below the initial stretch. -/
theorem LiesBelow.of_head {R F : Diagram} {G c m : ℕ}
    (bound : ∀ k ≤ c, (G + k ∈ boundaryY F → k ∈ boundaryY R) ∧
      (k ∈ boundaryX R → k ≠ span R → G + k ∈ boundaryX F ∧ G + k ≠ span F))
    (beginning : ∀ k, c < k → k < m → (G + k ∈ boundaryY F ↔ k ∈ boundaryY R) ∧
      ((k ∈ boundaryX R ∧ k ≠ span R) ↔ (G + k ∈ boundaryX F ∧ G + k ≠ span F))) :
    LiesBelow R F G m := by
  refine ⟨fun k hk h => ?_, fun k hk h h' => ?_⟩
  · rcases le_or_gt k c with hc | hc
    · exact (bound k hc).1 h
    · exact (beginning k hc hk).1.1 h
  · rcases le_or_gt k c with hc | hc
    · exact (bound k hc).2 h h'
    · exact (beginning k hc hk).2.1 ⟨h, h'⟩

/-- **The passage through a head** for two words (`lem:short-slab`).  The windows start at the
positions `s + 1`, `s' + 1`, carry the same masks on their first `g` positions, with a cut
there; from the head on both lie below the initial stretch of the root, which ends at a
separation.  Then the entries agree at every row after the opening of the head. -/
theorem passage_of_heads {N M M' s s' g : ℕ} {R A B : Diagram} {hR : IsConnectedSkew R}
    {hN : span R = N} {hA : IsConnectedSkew A} {hM : span A = M} {hB : IsConnectedSkew B}
    {hM' : span B = M'} (w : Window hA hM s n) (w' : Window hB hM' s' n)
    (pre : Window hA hM s g) (hg : g < n) (hle : n - g ≤ N + 1) (sep : Sep hR hN (n - g - 1))
    (units : CommonUnits hR hA n) (units' : CommonUnits hR hB n)
    (beforeY : ∀ k < g, (s + 1 + k ∈ boundaryY A ↔ s' + 1 + k ∈ boundaryY B))
    (beforeX : ∀ k < g, ((s + 1 + k ∈ boundaryX A ∧ s + 1 + k ≠ M) ↔
      (s' + 1 + k ∈ boundaryX B ∧ s' + 1 + k ≠ M')))
    (below : LiesBelow R A (s + 1 + g) (n - g)) (below' : LiesBelow R B (s' + 1 + g) (n - g))
    {i j : Fin n} (hi : g < i.val) : wK w i j = wK w' i j := by
  set U := UpperMask.initial hR hN (n := n - g) (by omega) hle sep with hU
  have US : ∀ k : Fin (n - g), k.val ∈ boundaryY R → k ∈ U.S := fun k hk => by
    simp only [hU, UpperMask.initial]
    exact mem_filter.2 ⟨mem_univ _, hk⟩
  have UP : ∀ k : Fin (n - g), k ∈ U.P → k.val ∈ boundaryX R ∧ k.val ≠ span R := by
    intro k hk
    rw [hU, UpperMask.mem_initial_P, ← hN] at hk
    exact hk
  have memS : ∀ {D : Diagram} {hD : IsConnectedSkew D} {K t : ℕ} {hK : span D = K}
      (v : Window hD hK t n) (p : Fin n), p ∈ wS v ↔ t + 1 + p.val ∈ boundaryY D := by
    intro D hD K t hK v p
    unfold wS
    rw [mem_filter]
    exact and_iff_right (mem_univ p)
  have memP : ∀ {D : Diagram} {hD : IsConnectedSkew D} {K t : ℕ} {hK : span D = K}
      (v : Window hD hK t n) (p : Fin n),
      p ∈ wP v ↔ t + 1 + p.val ∈ boundaryX D ∧ t + 1 + p.val ≠ K := by
    intro D hD K t hK v p
    unfold wP
    rw [mem_filter]
    exact and_iff_right (mem_univ p)
  have key : (wK w - wK w') i j = 0 := by
    refine passage_interior U w w' pre hg.le units units' (fun k hk => ?_) (fun k hk => ?_)
      (fun k p hp hm => ?_) (fun k p hp hm => ?_) (fun k p hp hm => ?_) (fun k p hp hm => ?_) hi
    · rw [memS, memS]
      exact beforeY _ hk
    · rw [memP, memP]
      exact beforeX _ hk
    · rw [memS, hp, show s + 1 + (g + k.val) = s + 1 + g + k.val by omega] at hm
      exact US k (below.inputs _ k.isLt hm)
    · rw [memP, hp, show s + 1 + (g + k.val) = s + 1 + g + k.val by omega, ← hM]
      exact below.tests _ k.isLt (UP k hm).1 (UP k hm).2
    · rw [memS, hp, show s' + 1 + (g + k.val) = s' + 1 + g + k.val by omega] at hm
      exact US k (below'.inputs _ k.isLt hm)
    · rw [memP, hp, show s' + 1 + (g + k.val) = s' + 1 + g + k.val by omega, ← hM']
      exact below'.tests _ k.isLt (UP k hm).1 (UP k hm).2
  rwa [Matrix.sub_apply, sub_eq_zero] at key

/-- The row of five cells has separated heads at `b = 2`, `c = 1`, and its heads lie below its
initial stretch.  All its entries vanish, so this shows consistency only. -/
theorem separatedHeads_nonvacuous :
    ∃ F : Diagram, IsConnectedSkew F ∧ span F = 5 ∧ HeadCuts F 5 2 1 ∧ LiesBelow F F 2 2 := by
  have hA : IsConnectedSkew (rowCells 0 5) := isConnectedSkew_rowCells (by norm_num)
  have hs : span (rowCells 0 5) = 5 := by unfold rowCells; decide
  have hY : boundaryY (rowCells 0 5) = {0} := by unfold rowCells; decide
  have hX : boundaryX (rowCells 0 5) = {5} := by unfold rowCells; decide
  have c : ∀ k, k = 1 ∨ k = 3 → IsCut (rowCells 0 5) k := by
    intro k hk
    refine ⟨by rw [hs]; omega, ?_⟩
    rcases hk with rfl | rfl <;>
    · unfold rowCells heightB wordHeight
      decide
  refine ⟨_, hA, hs, ⟨⟨2, rfl⟩, fun i h1 h2 => c _ (by omega), fun i h => c _ (by omega)⟩,
    ⟨fun k _ h => ?_, fun k hk h _ => ?_⟩⟩
  · rw [hY, mem_singleton] at h
    omega
  · rw [hX, mem_singleton] at h
    omega

end SkewExistenceAyb.Slab
