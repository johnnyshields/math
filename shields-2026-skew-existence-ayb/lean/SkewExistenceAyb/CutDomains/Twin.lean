/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.DomainCuts

/-!
# A domain together with its turn

`Twin` carries a domain of the comparison and a domain of the turned comparison whose first word
has the letters of the turn of the first.  The whole word is one (`Twin.root`), and a wide item of
a twin is a twin (`Twin.child`), so the closings of the turned domain are at hand in every domain.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' E E' : Diagram} {N a l b c A C o : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
  {k : Coequal D D' l} {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0}
  {kT : Coequal E E' l} {krT : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent kT.xM i j = 0}

/-- A wide item of a domain is a domain, with the letters of the item and the diagonal entries of
the smallest domain. -/
theorem Sub.child_word {k : Coequal D D' l}
    {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0}
    (S : Sub h hreach b c B k kr a) (cb : c < b) (least : ∀ p, Periodic B p → p = 0)
    {a' l' : ℕ} (hpos : IsPositiveItem (wordX D) (wordY D) a' (a' + l')) (al : a' + l' < l)
    (wide : b + c < l') :
    ∃ (E E' : Diagram) (k' : Coequal E E' l')
      (kr' : ∀ i j, i + j + 0 < l' → SkewExistenceAyb.ent k'.xM i j = 0),
      b ∣ a' ∧ (l' : ZMod b) = c ∧ Sub h hreach b c B k' kr' (a + a') ∧
        (∀ y, 0 < y → y < l' →
          diagEntry (b + c) E k'.left y = diagEntry (b + c) D k.left (a' + y)) ∧
        ∀ j ≤ l', wordX E j = wordX D (a' + j) ∧ wordY E j = wordY D (a' + j) := by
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
  have diag : ∀ y, 0 < y → y < l' →
      diagEntry (b + c) (itemWord k.left hpos alF) M.coequal.left y
        = diagEntry (b + c) D k.left (a' + y) := fun y y0 yl => by
    have W : Wide D (b + c) (a' + y) (a' + y + 1) a' l' :=
      ⟨hpos, alF, wide, by omega, by omega⟩
    rw [diagEntry_item k.left (by omega) W, show a' + y - a' = y by omega]
  refine ⟨_, _, M.coequal, reach, ha, hl, ?_, diag, fun j jl => ⟨hD.wordX_eq j jl, hD.wordY_eq j
      jl⟩⟩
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


/-- Positive items depend on the letters only. -/
theorem item_of_letters {A A' : Diagram} {l a w : ℕ}
    (e : ∀ j ≤ l, wordX A j = wordX A' j ∧ wordY A j = wordY A' j) (fit : a + w < l)
    (pos : IsPositiveItem (wordX A) (wordY A) a (a + w)) :
    IsPositiveItem (wordX A') (wordY A') a (a + w) := by
  have height : ∀ k ≤ l, wordHeight (wordX A) (wordY A) k = wordHeight (wordX A') (wordY A') k :=
    fun k hk => sum_congr rfl fun i hi => by
      rw [mem_range] at hi
      rw [(e i (by omega)).1, (e i (by omega)).2]
  have := pos.lt
  exact ⟨pos.one_le, pos.lt, (height _ (by omega)).symm.trans pos.cut,
    (height _ (by omega)).symm.trans pos.ret,
    fun k h1 h2 => (height k (by omega)) ▸ pos.above k h1 h2⟩

/-- The letters of the turn depend on the letters only. -/
theorem rotate_letters {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A') {l : ℕ}
    (h : span A = l) (h' : span A' = l)
    (e : ∀ j ≤ l, wordX A j = wordX A' j ∧ wordY A j = wordY A' j) (m : ℕ) (ml : m ≤ l) :
    wordX (SkewGluing.rotate A) m = wordX (SkewGluing.rotate A') m ∧
      wordY (SkewGluing.rotate A) m = wordY (SkewGluing.rotate A') m := by
  rw [wordX_rotate hA (by omega), wordX_rotate hA' (by omega), wordY_rotate hA (by omega),
    wordY_rotate hA' (by omega), h, h']
  exact ⟨(e (l - m) (by omega)).2, (e (l - m) (by omega)).1⟩

/-- A domain of the comparison with a domain of the turned comparison carrying the turned word. -/
structure Twin (h : Coequal F G N)
    (hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0) (b c : ℕ)
    (B : ZMod b → HField) {D D' E E' : Diagram} {l : ℕ} (k : Coequal D D' l)
    (kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0) (o : ℕ) (kT : Coequal E E' l)
    (krT : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent kT.xM i j = 0) : Prop where
  sub : Sub h hreach b c B k kr o
  turn : Sub h.rot (reach_rot hreach) b c (fun z => -B z) kT krT (N - o - l)
  letters : ∀ j ≤ l, wordX E j = wordX (SkewGluing.rotate D) j ∧
    wordY E j = wordY (SkewGluing.rotate D) j
  diag : DiagChain h b c D k.left l o
  diagTurn : DiagChain h.rot b c E kT.left l (N - o - l)

/-- The whole word is a twin. -/
theorem Twin.root (H : CutHeading h hreach b c A C B) :
    Twin h hreach b c B h hreach 0 h.rot (reach_rot hreach) where
  sub := Sub.root H.facts H.two
  turn := by
    rw [show N - 0 - N = 0 by omega]
    exact Sub.root H.turned.facts H.two
  letters _ _ := ⟨rfl, rfl⟩
  diag := DiagChain.root
  diagTurn := by
    rw [show N - 0 - N = 0 by omega]
    exact DiagChain.root

/-- **A wide item of a twin is a twin.** -/
theorem Twin.child (W : Twin h hreach b c B k kr o kT krT) (H : CutHeading h hreach b c A C B)
    {a w : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) a (a + w)) (al : a + w < l)
    (wide : b + c < w) :
    ∃ (P P' Q Q' : Diagram) (j : Coequal P P' w)
      (jr : ∀ i m, i + m + 0 < w → SkewExistenceAyb.ent j.xM i m = 0) (jT : Coequal Q Q' w)
      (jrT : ∀ i m, i + m + 0 < w → SkewExistenceAyb.ent jT.xM i m = 0),
      b ∣ a ∧ (w : ZMod b) = c ∧ Twin h hreach b c B j jr (o + a) jT jrT ∧
        ∀ m ≤ w, wordX P m = wordX D (a + m) ∧ wordY P m = wordY D (a + m) := by
  have cb := H.cb
  obtain ⟨P, P', j, jr, ha, hw, S', dg, letters⟩ :=
    W.sub.child_word cb H.least pos al wide
  have alD : a + w < span D := k.span_left.symm ▸ al
  have spec := itemWord_spec k.left pos alD
  have Wd : Wide D (b + c) a (a + w) a w := ⟨pos, alD, wide, le_rfl, le_rfl⟩
  have turned := spec.turn k.left k.span_left
  have WdT := Wd.turn k.left k.span_left
  have posE : IsPositiveItem (wordX E) (wordY E) (l - (a + w)) (l - (a + w) + w) :=
    item_of_letters (fun m ml => ⟨(W.letters m ml).1.symm, (W.letters m ml).2.symm⟩)
      (by have := pos.one_le; omega) WdT.1
  have alT : l - (a + w) + w < l := by have := pos.one_le; omega
  have L' : ∀ p, Periodic (fun z => -B z) p → p = 0 := fun p hp =>
    H.least p fun z => neg_injective (hp z)
  obtain ⟨Q, Q', jT, jrT, -, -, T', dgT, lettersT⟩ :=
    W.turn.child_word cb L' posE alT wide
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
  have off : N - o - l + (l - (a + w)) = N - (o + a) - w := by
    have := W.sub.fit
    omega
  refine ⟨P, P', Q, Q', j, jr, jT, jrT, ha, hw, ?_, letters⟩
  -- the item word of the parent, the item word of `D`
  have PD : ∀ m ≤ w, wordX P m = wordX (itemWord k.left pos alD) m ∧
      wordY P m = wordY (itemWord k.left pos alD) m := fun m mw => by
    rw [(letters m mw).1, (letters m mw).2, spec.wordX_eq m mw, spec.wordY_eq m mw]
    exact ⟨rfl, rfl⟩
  have QP : ∀ m ≤ w, wordX Q m = wordX (SkewGluing.rotate P) m ∧
      wordY Q m = wordY (SkewGluing.rotate P) m := by
    intro m mw
    have sP : span P = w := j.span_left
    have sI : span (itemWord k.left pos alD) = w := spec.span_eq
    have rot : wordX (SkewGluing.rotate P) m = wordX (SkewGluing.rotate (itemWord k.left pos
        alD)) m ∧
        wordY (SkewGluing.rotate P) m = wordY (SkewGluing.rotate (itemWord k.left pos alD)) m :=
      rotate_letters j.left spec.connected sP sI PD m mw
    have t1 := turned.wordX_eq m mw
    have t2 := turned.wordY_eq m mw
    rw [(lettersT m mw).1, (lettersT m mw).2, rot.1, rot.2, t1, t2]
    exact W.letters (l - (a + w) + m) (by omega)
  refine
    { sub := S'
      turn := off ▸ T'
      letters := QP
      diag := fun y y0 yw y1 y2 => ?_
      diagTurn := fun y y0 yw y1 y2 => ?_ }
  · have c1 : ((a + y : ℕ) : ZMod b) = y := by rw [Nat.cast_add, az, zero_add]
    rw [dg y y0 yw, W.diag (a + y) (by omega) (by omega) (by rwa [c1]) (by rwa [c1]),
      show o + (a + y) = o + a + y by omega]
  · have lc : (l : ZMod b) = c := W.sub.facts.span
    have az' : ((l - (a + w) : ℕ) : ZMod b) = 0 := by
      rw [Nat.cast_sub al.le, Nat.cast_add, lc, az, hw, zero_add, sub_self]
    have c1 : ((l - (a + w) + y : ℕ) : ZMod b) = y := by rw [Nat.cast_add, az', zero_add]
    have := pos.one_le
    rw [dgT y y0 yw, W.diagTurn (l - (a + w) + y) (by omega) (by omega) (by rwa [c1])
      (by rwa [c1]), show N - o - l + (l - (a + w) + y) = N - (o + a) - w + y by
        rw [← off]; omega]

end SkewExistenceAyb.CutDomains
