/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.DiagonalEntry
import SkewExistenceAyb.Boxes.CutWordInstance

/-!
# Reach zero in `lem:two-cuts`

With items of any width.

* `diag_identity`, `diag_step`: both identities of `eq:cut-difference` at reach zero for the
  diagonal entries of the smallest domain.
* `diag_translate`: **the diagonal entries of the smallest domain translate by `b`** at every
  private position, at level zero included.
* `diag_class`: they depend only on the class of a private position.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes

variable {F G : Diagram} {N b c x h₀ A C : ℕ} {B : ZMod b → HField} {h : Coequal F G N}
  {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- The difference of the diagonal entries of the smallest domain at `x` and `x + b`, on private
positions; zero elsewhere. -/
noncomputable def diagDiff (h : Coequal F G N) (b c x : ℕ) : HField :=
  if 0 < x ∧ x + b < N ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) ≠ c then
    diagEntry (b + c) F h.left x - diagEntry (b + c) F h.left (x + b)
  else 0

/-- A domain for a placement of length `m`, with the diagonal entries of the word at its two
ends. -/
theorem diag_place (H : CutHeading h hreach b c A C B) {y m : ℕ} (mb : m < b) (fit : y + m < N)
    (y1 : (y : ZMod b) ≠ 0) :
    ∃ (X X' : Diagram) (l : ℕ) (k : Coequal X X' l)
      (kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0) (o x : ℕ),
      Sub h hreach b c B k kr o ∧ (x : ZMod b) = y ∧ x + m < l ∧
        (∀ a' l', IsPositiveItem (wordX X) (wordY X) a' (a' + l') → a' + l' < l → b + c < l' →
          ¬(a' < x ∧ x + m < a' + l')) ∧
        ∀ t, t = 0 ∨ t = m → ((y : ZMod b) + t) ≠ 0 → ((y : ZMod b) + t) ≠ c →
          (k.board 0 kr).ent (x + t : ℕ) (x + t : ℕ) = diagEntry (b + c) F h.left (y + t) := by
  have cb := H.cb
  have root := Sub.root (hreach := hreach) H.facts H.two
  obtain ⟨X, X', l, k, kr, o, x, S, G, e1, e2, e3, e4⟩ :=
    root.exists_inner_diag (x := y) (m := m) cb H.least fit DiagChain.root
  refine ⟨X, X', l, k, kr, o, x, S, e2, e3, e4, fun t ht t1 t2 => ?_⟩
  have c1 : ((x + t : ℕ) : ZMod b) = y + t := by rw [Nat.cast_add, e2]
  have x0 : 0 < x := Nat.pos_of_ne_zero fun z => y1 (by rw [← e2, z, Nat.cast_zero])
  have xt : x + t < l := by omega
  rw [raw_diag S.facts cb S.two H.least (y := x + t) (by omega) xt (by rwa [c1]) (by rwa [c1])
    (fun a' l' pos al wide ay ya => by
      have out := e4 a' l' pos al wide
      rcases ht with rfl | rfl <;> omega),
    G (x + t) (by omega) xt (by rwa [c1]) (by rwa [c1]),
    show o + (x + t) = y + t by omega]

/-- **The second identity of `eq:cut-difference`** at reach zero. -/
theorem diag_identity (H : CutHeading h hreach b c A C B) (x : ℕ) :
    (B x + B x) * diagDiff h b c x = 0 := by
  unfold diagDiff
  split_ifs with p
  swap
  · rw [mul_zero]
  obtain ⟨x0, fit, x1, x2⟩ := p
  by_cases z : B x = 0
  · rw [z, add_zero, zero_mul]
  have b0 : 0 < b := by have := H.cb; omega
  have eb : ((x + b : ℕ) : ZMod b) = x := by rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  obtain ⟨X, X', l, k, kr, o, y, S, e2, e3, e4, v⟩ :=
    diag_place H (y := x) (m := 0) b0 (by omega) x1
  obtain ⟨Z, Z', l', q, qr, p, w, S', f2, f3, f4, v'⟩ :=
    diag_place H (y := x + b) (m := 0) b0 (by omega) (by rwa [eb])
  have s := sub_diag (x₁ := y) (x₂ := w) H S S' (by rw [e2, f2, eb]) (by rwa [e2])
    (by rwa [e2]) (by rwa [e2]) (by omega) (by omega) e4 f4
  have s1 := v 0 (Or.inl rfl) (by rwa [Nat.cast_zero, add_zero])
    (by rwa [Nat.cast_zero, add_zero])
  have s2 := v' 0 (Or.inl rfl) (by rwa [Nat.cast_zero, add_zero, eb])
    (by rwa [Nat.cast_zero, add_zero, eb])
  simp only [Nat.add_zero] at s1 s2
  rw [← s1, ← s2, s, sub_self, mul_zero]

/-- **The first identity of `eq:cut-difference`** at reach zero. -/
theorem diag_step (H : CutHeading h hreach b c A C B) (x h₀ : ℕ) (x0 : 0 < x)
    (x1 : (x : ZMod b) ≠ 0) (x2 : (x : ZMod b) ≠ c) (h0 : 0 < h₀) (hb : h₀ < b)
    (fit : x + h₀ < N - b) (land : (x : ZMod b) + h₀ ≠ 0) :
    (B ((x : ZMod b) + h₀) - B h₀) * diagDiff h b c x
      + (B x + B h₀) * diagDiff h b c (x + h₀) = 0 := by
  have cb := H.cb
  have eb : ((x + b : ℕ) : ZMod b) = x := by rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  obtain ⟨X, X', l, k, kr, o, y, S, e2, e3, e4, v⟩ :=
    diag_place H (y := x) (m := h₀) hb (by omega) x1
  obtain ⟨Z, Z', l', q, qr, p, w, S', f2, f3, f4, v'⟩ :=
    diag_place H (y := x + b) (m := h₀) hb (by omega) (by rwa [eb])
  have y0 : 0 < y := Nat.pos_of_ne_zero fun z => x1 (by rw [← e2, z, Nat.cast_zero])
  have w0 : 0 < w := Nat.pos_of_ne_zero fun z => x1 (by rw [← eb, ← f2, z, Nat.cast_zero])
  have main := sub_first_zero (x₁ := y) (x₂ := w) (h₀ := h₀) H S S' (by rw [e2, f2, eb]) y0 w0
    (by rwa [e2]) (by rwa [e2]) h0 hb e3 f3 (by rwa [e2])
    (fun _ => by
      have d := sub_word_diag H.facts cb H.least S hb
      have d' := sub_word_diag H.facts cb H.least S' hb
      exact ⟨d.1.trans d'.1.symm, d.2.trans d'.2.symm⟩) e4 f4
  have s1 := v 0 (Or.inl rfl) (by rwa [Nat.cast_zero, add_zero])
    (by rwa [Nat.cast_zero, add_zero])
  have s2 := v' 0 (Or.inl rfl) (by rwa [Nat.cast_zero, add_zero, eb])
    (by rwa [Nat.cast_zero, add_zero, eb])
  simp only [Nat.add_zero] at s1 s2
  have D1 : diagDiff h b c x
      = diagEntry (b + c) F h.left x - diagEntry (b + c) F h.left (x + b) := by
    rw [diagDiff, ite_eq_left ⟨x0, by omega, x1, x2⟩]
  rw [e2, s1, s2, ← D1] at main
  by_cases mix : (x : ZMod b) + h₀ = c
  · have z : B x + B h₀ = 0 := by
      have q' : (x : ZMod b) = c - h₀ := by linear_combination mix
      rw [q', H.facts.odd, neg_add_cancel]
    rw [z, zero_mul, add_zero] at main ⊢
    exact main
  have t1 := v h₀ (Or.inr rfl) land mix
  have t2 := v' h₀ (Or.inr rfl) (by rwa [eb]) (by rwa [eb])
  have D2 : diagDiff h b c (x + h₀) = diagEntry (b + c) F h.left (x + h₀)
      - diagEntry (b + c) F h.left (x + b + h₀) := by
    rw [diagDiff, ite_eq_left ⟨by omega, by omega, by rwa [Nat.cast_add],
      by rwa [Nat.cast_add]⟩, show x + h₀ + b = x + b + h₀ by omega]
  rw [t1, t2, ← D2] at main
  exact main

/-- The differences of the turned comparison are those of the reflected position. -/
theorem diag_turn (NZ : (N : ZMod b) = c) (x : ℕ) :
    diagDiff h.rot b c x = -diagDiff h b c (N - b - x) := by
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have cls : ∀ x, x + b < N → ((N - b - x : ℕ) : ZMod b) = c - x := fun x q => by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), NZ, self, sub_zero]
  have iff : (0 < x ∧ x + b < N ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) ≠ c) ↔
      (0 < N - b - x ∧ N - b - x + b < N ∧ ((N - b - x : ℕ) : ZMod b) ≠ 0 ∧
        ((N - b - x : ℕ) : ZMod b) ≠ c) := by
    constructor
    · rintro ⟨x0, fit, x1, x2⟩
      have ne : N - b - x ≠ 0 := fun z => x2 (by
        have q : N = x + b := by omega
        have := NZ
        rwa [q, Nat.cast_add, self, add_zero] at this)
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [cls x fit]
        exact fun q => x2 (sub_eq_zero.1 q).symm
      · rw [cls x fit]
        exact fun q => x1 (sub_eq_self.1 q)
    · rintro ⟨y0, fit, y1, y2⟩
      have xl : x + b < N := by omega
      rw [cls x xl] at y1 y2
      have x1 : (x : ZMod b) ≠ 0 := fun q => y2 (by rw [q, sub_zero])
      refine ⟨Nat.pos_of_ne_zero fun z => x1 (by rw [z, Nat.cast_zero]), xl, x1,
        fun q => y1 (by rw [q, sub_self])⟩
  unfold diagDiff
  by_cases p : 0 < x ∧ x + b < N ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) ≠ c
  swap
  · rw [ite_eq_right p, ite_eq_right (mt iff.2 p), neg_zero]
  have rot : ∀ y, y ≤ N → diagEntry (b + c) (SkewGluing.rotate F) h.rot.left y
      = diagEntry (b + c) F h.left (N - y) := fun y yN => by
    have q := diagEntry_rotate (g := b + c) (y := N - y) h.left h.span_left (by omega)
    rwa [show N - (N - y) = y by omega] at q
  have fit := p.2.1
  rw [ite_eq_left p, ite_eq_left (iff.1 p), rot x (by omega), rot (x + b) (by omega), neg_sub,
    show N - b - x + b = N - x by omega, show N - (x + b) = N - b - x by omega]

/-- **The diagonal entries of the smallest domain translate by `b`** (`lem:two-cuts`, reach zero),
at every private position. -/
theorem diag_translate (H : CutHeading h hreach b c A C B) (x1 : (x : ZMod b) ≠ 0)
    (x2 : (x : ZMod b) ≠ c) (fit : x + b < N) :
    diagEntry (b + c) F h.left x = diagEntry (b + c) F h.left (x + b) := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have : NeZero b := ⟨b0.ne'⟩
  have NZ : (N : ZMod b) = c := H.facts.span
  have H' := H.turned
  have supp : ∀ {F' G' : Diagram} (g : Coequal F' G' N) x, diagDiff g b c x ≠ 0 →
      0 < x ∧ x < N - b - 0 ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) + (0 : ℕ) ≠ c := by
    intro F' G' g x nz
    unfold diagDiff at nz
    split_ifs at nz with p
    swap
    · exact absurd rfl nz
    exact ⟨p.1, by omega, p.2.2.1, by rw [Nat.cast_zero, add_zero]; exact p.2.2.2⟩
  have row : ∀ {F' G' : Diagram} (g : Coequal F' G' N) (k : ℕ), diagDiff g b c (c + k * b) = 0 := by
    intro F' G' g k
    unfold diagDiff
    refine ite_eq_right fun p => p.2.2.2 ?_
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  have zero : ∀ x, diagDiff h b c x = 0 := by
    refine levels_vanish (N := N) (T := 0) (B := B) (D := diagDiff h b c)
      (D' := diagDiff h.rot b c) cb b0 H.long NZ H.least H.facts.odd (supp h) (supp h.rot)
      (fun x => by rw [Nat.sub_zero]; exact diag_turn NZ x)
      (fun x => by rw [Nat.cast_zero, add_zero]; exact diag_identity H x)
      (fun x => by rw [Nat.cast_zero, add_zero]; exact diag_identity H' x)
      (fun x h₀ x0 x1 x2 h0 hb fit land => ?_) (fun x h₀ x0 x1 x2 h0 hb fit land => ?_)
      (fun _ _ _ k _ => row h k) (fun _ _ _ k _ => row h.rot k)
      (fun _ _ _ k _ => by rw [row h, row h, neg_zero])
      (fun _ _ _ k _ => by rw [row h.rot, row h.rot, neg_zero])
    · rw [Nat.cast_zero, add_zero] at x2 ⊢
      exact diag_step H x h₀ x0 x1 x2 h0 (by omega) (by omega) land
    · rw [Nat.cast_zero, add_zero] at x2 ⊢
      exact diag_step H' x h₀ x0 x1 x2 h0 (by omega) (by omega) land
  have x0 : 0 < x := Nat.pos_of_ne_zero fun z => x1 (by rw [z, Nat.cast_zero])
  have := zero x
  rwa [diagDiff, ite_eq_left ⟨x0, fit, x1, x2⟩, sub_eq_zero] at this

/-- The diagonal entries of the smallest domain depend only on the class of a private position. -/
theorem diag_class (H : CutHeading h hreach b c A C B) {y y' : ℕ} (e : (y : ZMod b) = y')
    (y1 : (y : ZMod b) ≠ 0) (y2 : (y : ZMod b) ≠ c) (fit : y < N) (fit' : y' < N) :
    diagEntry (b + c) F h.left y = diagEntry (b + c) F h.left y' := by
  have up : ∀ n z : ℕ, (z : ZMod b) ≠ 0 → (z : ZMod b) ≠ c → z + n * b < N →
      diagEntry (b + c) F h.left z = diagEntry (b + c) F h.left (z + n * b) := by
    intro n
    induction n with
    | zero => intro z _ _ _; rw [zero_mul, add_zero]
    | succ n ih =>
      intro z z1 z2 q
      rw [Nat.succ_mul] at q
      have c1 : ((z + n * b : ℕ) : ZMod b) = z := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      rw [ih z z1 z2 (by omega), diag_translate H (x := z + n * b) (by rwa [c1]) (by rwa [c1])
        (by omega), Nat.succ_mul, Nat.add_assoc]
  have m : y % b = y' % b := (ZMod.natCast_eq_natCast_iff _ _ _).1 e
  have one : ∀ u v : ℕ, u % b = v % b → u ≤ v → (u : ZMod b) ≠ 0 → (u : ZMod b) ≠ c → v < N →
      diagEntry (b + c) F h.left u = diagEntry (b + c) F h.left v := by
    intro u v q uv u1 u2 vN
    obtain ⟨n, hn⟩ : b ∣ v - u := (Nat.modEq_iff_dvd' uv).1 q
    have ev : v = u + n * b := by rw [mul_comm]; omega
    rw [ev]
    exact up n u u1 u2 (by omega)
  rcases le_total y y' with q | q
  · exact one y y' m q y1 y2 fit'
  · exact (one y' y m.symm q (by rwa [← e]) (by rwa [← e]) fit).symm

/-- The hypotheses hold on two coequal words of span `12` with `b = 3`, `c = 0`, and the statement
joins the positions `1` and `10`. -/
theorem diag_class_satisfiable :
    ∃ (F G : Diagram) (h : Coequal F G 12),
      diagEntry (3 + 0) F h.left 1 = diagEntry (3 + 0) F h.left 10 := by
  obtain ⟨F, G, h, hreach, B, B0, least, L, -, cutA, cutC⟩ := cut_words_satisfiable
  have H : CutHeading h hreach 3 0 3 3 B :=
    { facts := L
      cb := by omega
      long := by decide
      least := least
      bA := le_rfl
      AN := by omega
      bdA := dvd_rfl
      cutA := cutA
      bC := le_rfl
      CN := by omega
      bdC := by decide
      cutC := cutC }
  exact ⟨F, G, h, diag_class H (y := 1) (y' := 10) (by decide) (by decide) (by decide)
    (by omega) (by omega)⟩

end SkewExistenceAyb.CutDomains
