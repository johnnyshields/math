/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Descent

/-!
# The domains of the lower comparison at every depth

The domains of `subsec:full-domains`: the word and, recursively, the positive items wider than
`b + c` of a domain.

* `Sub`: a coequal pair placed at an offset of the word, with its facts, its differentiated values,
  derivatives, end strips and smallest-domain entries those of the word.
* `Sub.root`, `Sub.child`: the word is a domain, and a wide item of a domain is a domain.
* `Sub.exists_inner`: for every start there is a domain in which no wide item contains
  `[x, x + m]` strictly.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N a l b c m x : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- A domain of span `l` of the comparison, placed at the offset `a` of the word. -/
structure Sub (h : Coequal F G N)
    (hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0) (b c : ℕ)
    (B : ZMod b → HField) {D D' : Diagram} {l : ℕ} (k : Coequal D D' l)
    (kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0) (a : ℕ) : Prop where
  facts : LowerFacts (k.board 0 kr) b c B
  two : 2 * b ≤ l
  offset : b ∣ a
  fit : a + l ≤ N
  units : Slab.CommonUnits h.left k.left b
  arms : ∀ v x i, v < b → Valid l b c v x → Valid N b c v i → (x : ZMod b) = i →
    (k.board 0 kr).arm v x = (h.board 0 hreach).arm v i
  deriv : ∀ v x i t, v < b → Valid l b c v x → Valid N b c v i → (x : ZMod b) = i → v ≤ t →
    0 < t → t ≤ l → (v < t ∨ ¬b ∣ x - v) →
    (k.board 0 kr).deriv x (l - (x - v)) (l - t)
      = (h.board 0 hreach).deriv i (N - (i - v)) (N - t)
  opening : ∀ p j, p < j → j ≤ b →
    SkewExistenceAyb.ent (cM k.left k.span_left) p (l - j)
      = SkewExistenceAyb.ent (cM h.left h.span_left) p (N - j)
  closing : ∀ p j, p < j → j ≤ b →
    SkewExistenceAyb.ent (cM k.rot.left k.rot.span_left) p (l - j)
      = SkewExistenceAyb.ent (cM h.rot.left h.rot.span_left) p (N - j)
  entries : ∀ p q, p < q → q ≤ l →
    domEntry (b + c) D k.left p q = domEntry (b + c) F h.left (a + p) (a + q)

/-- The word is a domain. -/
theorem Sub.root (L : LowerFacts (h.board 0 hreach) b c B) (N2 : 2 * b ≤ N) :
    Sub h hreach b c B h hreach 0 where
  facts := L
  two := N2
  offset := dvd_zero _
  fit := by omega
  units := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  arms v x i vb V V' e := arm_congr L vb V V' e
  deriv v x i t vb V V' e _ _ _ _ := by
    have entry : ∀ j, v ≤ j → j ≤ N →
        (h.board 0 hreach).X j (N - (j - v)) = (h.board 0 hreach).arm v j := by
      intro j vj jN
      change _ = armF (h.board 0 hreach).X N 0 v j
      rw [armF, ite_eq_left (by omega), show N + v - 0 - j = N - (j - v) by omega]
    exact L.deriv _ _ _ _ _ (by
      rw [entry x V.le V.fit, entry i V'.le V'.fit]
      exact arm_congr L vb V V' e)
  opening _ _ _ _ := rfl
  closing _ _ _ _ := rfl
  entries p q _ _ := by rw [Nat.zero_add, Nat.zero_add]

/-- **A wide item of a domain is a domain.** -/
theorem Sub.child {k : Coequal D D' l}
    {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0}
    (S : Sub h hreach b c B k kr a) (cb : c < b) (least : ∀ p, Periodic B p → p = 0)
    {a' l' : ℕ} (hpos : IsPositiveItem (wordX D) (wordY D) a' (a' + l')) (al : a' + l' < l)
    (wide : b + c < l') :
    ∃ (E E' : Diagram) (k' : Coequal E E' l')
      (kr' : ∀ i j, i + j + 0 < l' → SkewExistenceAyb.ent k'.xM i j = 0),
      b ∣ a' ∧ (l' : ZMod b) = c ∧ Sub h hreach b c B k' kr' (a + a') := by
  have b0 : 0 < b := by omega
  have N2 := S.two
  have alF : a' + l' < span D := k.span_left.symm ▸ al
  have hD := itemWord_spec k.left hpos alF
  obtain ⟨ha, hl, long, ν1, μ1⟩ := lower_alignment S.facts cb N2 least hD hpos wide
  have rr : k.ReachLE 0 := fun i j _ _ ij => kr i j (by omega)
  obtain ⟨E', M, -⟩ := k.reach_match_item rr hD hpos (by omega)
  have reach := item_reach kr M
  have facts : LowerFacts (M.coequal.board 0 reach) b c B := by
    obtain ⟨-, W⟩ := child_lists kr (listsAt_of_facts S.facts cb N2) cb M ha (by omega) ν1 μ1
    exact facts_of_listsAt W cb (funext fun z => ite_eq_left rfl) S.facts.odd hl
  have U := Offsets.commonUnits_item (g := b) (n := b) M.left k.left ν1 μ1 le_rfl
  have az : (a' : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
  -- a position of the item as a position of the domain
  have valid : ∀ v x, Valid l' b c v x → Valid l b c v (a' + x) := by
    intro v x V
    have nd : ¬b ∣ a' + x ↔ ¬b ∣ x := by rw [Nat.dvd_add_right ha]
    have := V.le
    have := V.fit
    exact
      { le := by omega
        fit := by omega
        diag := fun v0 => by
          obtain ⟨d1, d2, d3⟩ := V.diag v0
          exact ⟨by omega, by omega, fun c0 => nd.2 (d3 c0)⟩
        joint := fun c0 vc => nd.2 (V.joint c0 vc) }
  have cast : ∀ x : ℕ, ((a' + x : ℕ) : ZMod b) = x := fun x => by rw [Nat.cast_add, az, zero_add]
  refine ⟨_, _, M.coequal, reach, ha, hl, ?_⟩
  have fit := S.fit
  refine
    { facts := facts
      two := by omega
      offset := Nat.dvd_add S.offset ha
      fit := by omega
      units := ⟨fun t ht => (S.units.left t ht).trans (U.left t ht),
        fun t ht => (S.units.right t ht).trans (U.right t ht)⟩
      arms := fun v x i vb V V' e => by
        rw [item_arm S.facts cb N2 M ha hl long ν1 μ1 vb V (valid v x V) (cast x).symm,
          S.arms v (a' + x) i vb (valid v x V) V' (by rw [cast, e])]
      deriv := fun v x i t vb V V' e vt t0 tl strict => by
        have st : v < t ∨ ¬b ∣ a' + x - v := by
          rcases strict with s | s
          · exact Or.inl s
          · have := V.le
            rw [show a' + x - v = a' + (x - v) by omega, Nat.dvd_add_right ha]
            exact Or.inr s
        rw [deriv_reference S.facts cb N2 least M ha hl long ν1 μ1 vb V (valid v x V)
          (cast x).symm vt t0 tl strict]
        exact S.deriv v (a' + x) i t vb (valid v x V) V' (by rw [cast, e]) vt t0 (by omega) st
      opening := fun p j pj jb => by
        rw [strip_entry S.facts cb least M (by omega) ν1 μ1 (x := p) (j := j) pj.le (by omega) jb
          (Or.inl pj)]
        exact S.opening p j pj jb
      closing := fun p j pj jb => by
        have e : M.turn.left.mu k.rot.left = M.left.nu k.left := by
          change uS (isConnectedSkew_rotate M.turn.left.connected)
              * (uS (isConnectedSkew_rotate k.rot.left))⁻¹ = uS M.left.connected * (uS k.left)⁻¹
          rw [uS_congr_diagram (isConnectedSkew_rotate M.turn.left.connected) M.left.connected
              (SkewGluing.rotate_rotate (D := itemWord k.left hpos alF)),
            uS_congr_diagram (isConnectedSkew_rotate k.rot.left) k.left
              (SkewGluing.rotate_rotate (D := D))]
        have s := strip_entry (h := k.rot) (hreach := reach_rot kr) S.facts.turned cb
          (fun p hp => least p fun z => neg_injective (hp z)) M.turn (by omega) μ1
          (fun s s0 sb => e ▸ ν1 s s0 sb) (x := p) (j := j) pj.le (by omega) jb (Or.inl pj)
        exact s.trans (S.closing p j pj jb)
      entries := fun p q pq ql => by
        have W : Wide D (b + c) (a' + p) (a' + q) a' l' :=
          ⟨hpos, alF, wide, by omega, by omega⟩
        have down : domEntry (b + c) (itemWord k.left hpos alF) M.coequal.left p q
            = domEntry (b + c) D k.left (a' + p) (a' + q) := by
          rw [domEntry_item k.left (by omega) W, show a' + p - a' = p by omega,
            show a' + q - a' = q by omega]
        rw [down, S.entries (a' + p) (a' + q) (by omega) (by omega),
          show a + (a' + p) = a + a' + p by omega, show a + (a' + q) = a + a' + q by omega] }

/-- **A domain for every start**: there is one, inside the given domain, in which no wide item
contains `[x, x + m]` strictly. -/
theorem Sub.exists_inner (cb : c < b) (least : ∀ p, Periodic B p → p = 0)
    {k : Coequal D D' l} {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0}
    (S : Sub h hreach b c B k kr a) (fit : x + m < l) :
    ∃ (E E' : Diagram) (l' : ℕ) (k' : Coequal E E' l')
      (kr' : ∀ i j, i + j + 0 < l' → SkewExistenceAyb.ent k'.xM i j = 0) (a' x' : ℕ),
      Sub h hreach b c B k' kr' a' ∧ a' + x' = a + x ∧ (x' : ZMod b) = x ∧ x' + m < l' ∧
        ∀ a₀ l₀, IsPositiveItem (wordX E) (wordY E) a₀ (a₀ + l₀) → a₀ + l₀ < l' →
          b + c < l₀ → ¬(a₀ < x' ∧ x' + m < a₀ + l₀) := by
  induction l using Nat.strong_induction_on generalizing D D' a x with
  | _ l ih =>
    by_cases inner : ∃ a₀ l₀, IsPositiveItem (wordX D) (wordY D) a₀ (a₀ + l₀) ∧ a₀ + l₀ < l ∧
        b + c < l₀ ∧ a₀ < x ∧ x + m < a₀ + l₀
    swap
    · exact ⟨D, D', l, k, kr, a, x, S, rfl, rfl, fit, fun a₀ l₀ p q w c' =>
        inner ⟨a₀, l₀, p, q, w, c'⟩⟩
    obtain ⟨a₀, l₀, pos, al, wide, ax, xm⟩ := inner
    have a1 := pos.one_le
    obtain ⟨E, E', k', kr', ha, -, S'⟩ := S.child cb least pos al wide
    obtain ⟨E₂, E₂', l₂, k₂, kr₂, a₂, x₂, T, e1, e2, e3, e4⟩ :=
      ih l₀ (by omega) (D := E) (D' := E') (a := a + a₀) (x := x - a₀) (k := k') (kr := kr') S'
        (by omega)
    refine ⟨E₂, E₂', l₂, k₂, kr₂, a₂, x₂, T, by omega, ?_, e3, e4⟩
    rw [e2, Nat.cast_sub ax.le, (ZMod.natCast_eq_zero_iff _ _).2 ha, sub_zero]

end SkewExistenceAyb.CutDomains
