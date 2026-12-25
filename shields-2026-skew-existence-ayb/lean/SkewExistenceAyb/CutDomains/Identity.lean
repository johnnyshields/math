/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.NearEnds
import SkewExistenceAyb.Boxes.LowerCut

/-!
# `eq:cut-difference` with the two placements in different domains

* `kernel_eq_dom_of_near`: an entry with private endpoints whose strictly containing wide items all
  have an end within `b` of it is the entry of the smallest domain.
* `placement_entries`: in a domain where no wide item strictly contains `[y, y + h + T]`, the two
  moving entries of grade `0` at the start `y` are entries of the smallest domain.
* `two_domain_identity`: the first identity of `eq:cut-difference` for two placements in two
  domains, from equality of the two derivatives, of the two weighted fixed entries and of the terms
  of positive grade.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes

variable {F G : Diagram} {N b c j x y h₀ T : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- An entry whose strictly containing wide items all end within `b` of it is the entry of the
smallest domain. -/
theorem kernel_eq_dom_of_near (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (N2 : 2 * b ≤ N) (least : ∀ p, Periodic B p → p = 0) (x1 : (x : ZMod b) ≠ 0)
    (j1 : (j : ZMod b) ≠ c) (xj : x < j)
    (near : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      a < x → j < a + l → x < a + b ∨ a + l < j + b) :
    SkewExistenceAyb.ent (cM h.left h.span_left) x (N - j) = domEntry (b + c) F h.left x j := by
  by_cases wide : ∃ al : ℕ × ℕ, Wide F (b + c) x j al.1 al.2
  swap
  · exact (domEntry_root h.left h.span_left fun a l w => wide ⟨(a, l), w⟩).symm
  obtain ⟨⟨a, l⟩, w⟩ := wide
  have alN : a + l < N := h.span_left ▸ w.2.1
  have long := w.2.2.1
  have ax := w.2.2.2.1
  have ja := w.2.2.2.2
  dsimp only at ax ja long alN
  obtain ⟨E, hE⟩ := exists_itemWord h.left w.1 w.2.1
  obtain ⟨d, e⟩ := wide_alignment L cb least hE w.1 (by omega)
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
  have ax' : a < x := lt_of_le_of_ne ax fun ae => x1 (by rw [← ae, az])
  have ja' : j < a + l := lt_of_le_of_ne ja fun je => j1 (by
    rw [je, Nat.cast_add, az, e, zero_add])
  have nr := near a l w.1 alN long ax' ja'
  have := kernel_eq_domEntry (h := h) (hreach := hreach) (a := a) (l := l) (x := x - a)
    (j := j - a) L cb N2 least w.1 alN long (by omega) (by omega) (by omega) (by omega)
  rwa [show a + (x - a) = x by omega, show a + (j - a) = j by omega] at this

/-- **The moving entries of grade `0`** of a placement at the start `y`, in a domain in which no
wide item strictly contains `[y, y + h₀ + T]`, are entries of the smallest domain. -/
theorem placement_entries (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (N2 : 2 * b ≤ N) (least : ∀ p, Periodic B p → p = 0) (T0 : 0 < T) (hb : h₀ ≤ b)
    (y1 : (y : ZMod b) ≠ 0) (y2 : (y : ZMod b) + T ≠ c)
    (outer : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      ¬(a < y ∧ y + h₀ + T < a + l)) :
    SkewExistenceAyb.ent (cM h.left h.span_left) y (N - (y + T))
        = domEntry (b + c) F h.left y (y + T) ∧
      ((y : ZMod b) + h₀ ≠ 0 → (y : ZMod b) + h₀ + T ≠ c →
        SkewExistenceAyb.ent (cM h.left h.span_left) (y + h₀) (N - (y + h₀ + T))
          = domEntry (b + c) F h.left (y + h₀) (y + h₀ + T)) := by
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have az : ∀ a : ℕ, b ∣ a → (a : ZMod b) = 0 := fun a d => (ZMod.natCast_eq_zero_iff _ _).2 d
  have aligned : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      b ∣ a ∧ (l : ZMod b) = c := by
    intro a l pos alN long
    obtain ⟨E, hE⟩ := exists_itemWord h.left pos (by rw [h.span_left]; exact alN)
    exact wide_alignment L cb least hE pos (by omega)
  constructor
  · have j1 : ((y + T : ℕ) : ZMod b) ≠ c := by rwa [Nat.cast_add]
    refine kernel_eq_dom_of_near L cb N2 least y1 j1 (by omega) fun a l pos alN long ay ja => ?_
    obtain ⟨d, e⟩ := aligned a l pos alN long
    have out : a + l ≤ y + h₀ + T := by
      by_contra n
      exact outer a l pos alN long ⟨ay, by omega⟩
    refine Or.inr (lt_of_le_of_ne (by omega) fun q => j1 ?_)
    have : ((a + l : ℕ) : ZMod b) = ((y + T + b : ℕ) : ZMod b) := by rw [q]
    rwa [Nat.cast_add, Nat.cast_add (y + T), az a d, e, self, zero_add, add_zero, eq_comm] at this
  · intro x1 j1
    rw [← Nat.cast_add] at x1
    rw [← Nat.cast_add, ← Nat.cast_add] at j1
    refine kernel_eq_dom_of_near L cb N2 least x1 j1 (by omega) fun a l pos alN long ay ja => ?_
    obtain ⟨d, -⟩ := aligned a l pos alN long
    have ay' : y ≤ a := by
      by_contra n
      exact outer a l pos alN long ⟨by omega, by omega⟩
    refine Or.inl (lt_of_le_of_ne (by omega) fun q => x1 ?_)
    have : ((y + h₀ : ℕ) : ZMod b) = ((a + b : ℕ) : ZMod b) := by rw [q]
    rwa [Nat.cast_add a, az a d, self, add_zero] at this

/-- **The first identity of `eq:cut-difference` across two domains.** -/
theorem two_domain_identity {B₁ B₂ : Board HField} (L₁ : LowerFacts B₁ b c B)
    (L₂ : LowerFacts B₂ b c B) {x₁ x₂ T h₀ : ℕ} (e : (x₁ : ZMod b) = x₂)
    (x0 : 0 < x₁) (y0 : 0 < x₂)
    (x2 : (x₁ : ZMod b) + T ≠ c) (h0 : 0 < h₀) (hb : h₀ < b ∨ h₀ = b ∧ 0 < T ∧ 0 < c)
    (fit₁ : x₁ + h₀ + T < B₁.l) (fit₂ : x₂ + h₀ + T < B₂.l) (land : (x₁ : ZMod b) + h₀ ≠ 0)
    (deriv : B₁.deriv (x₁ + h₀) (B₁.l - (x₁ + T)) (B₁.l - h₀)
      = B₂.deriv (x₂ + h₀) (B₂.l - (x₂ + T)) (B₂.l - h₀))
    (opening : B ((x₁ : ZMod b) + T) * B₁.ent ((h₀ : ℤ) - T) h₀
      = B ((x₁ : ZMod b) + T) * B₂.ent ((h₀ : ℤ) - T) h₀)
    (closing : B ((x₁ : ZMod b) + h₀) * B₁.ent ((B₁.l : ℤ) - h₀) ((B₁.l : ℤ) - h₀ + T)
      = B ((x₁ : ZMod b) + h₀) * B₂.ent ((B₂.l : ℤ) - h₀) ((B₂.l : ℤ) - h₀ + T))
    (higher : ∑ u ∈ Ico 1 (B₁.l + 1), B₁.armsZ (x₁ : ℕ) T h₀ (x₁ + h₀) (x₁ + T) u
      = ∑ u ∈ Ico 1 (B₂.l + 1), B₂.armsZ (x₂ : ℕ) T h₀ (x₂ + h₀) (x₂ + T) u) :
    (B ((x₁ : ZMod b) + h₀) - B h₀)
        * (B₁.ent x₁ (x₁ + T : ℕ) - B₂.ent x₂ (x₂ + T : ℕ))
      + (B ((x₁ : ZMod b) + T) + B h₀)
        * (B₁.ent (x₁ + h₀ : ℕ) (x₁ + h₀ + T : ℕ)
          - B₂.ent (x₂ + h₀ : ℕ) (x₂ + h₀ + T : ℕ)) = 0 := by
  have hle : h₀ ≤ b := by
    rcases hb with d | d
    exacts [d.le, d.1.le]
  have hne : c = 0 → (h₀ : ZMod b) ≠ 0 := by
    intro c0 z
    have : h₀ < b := by
      rcases hb with d | d
      · exact d
      · omega
    have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff h₀ b).1 z) this
    omega
  -- the expansion, the quadratic part and the term of grade `0` in either domain
  have domain : ∀ (Bd : Board HField), LowerFacts Bd b c B → ∀ y : ℕ, 0 < y →
      y + h₀ + T < Bd.l → (y : ZMod b) = x₁ →
      Bd.deriv (y + h₀) (Bd.l - (y + T)) (Bd.l - h₀)
        = ((B ((x₁ : ZMod b) + h₀) - B h₀) * Bd.ent y (y + T : ℕ)
          + (B ((x₁ : ZMod b) + T) + B h₀) * Bd.ent (y + h₀ : ℕ) (y + h₀ + T : ℕ)
          - B ((x₁ : ZMod b) + T) * Bd.ent ((h₀ : ℤ) - T) h₀
          - B ((x₁ : ZMod b) + h₀) * Bd.ent ((Bd.l : ℤ) - h₀) ((Bd.l : ℤ) - h₀ + T))
          + ∑ u ∈ Ico 1 (Bd.l + 1), Bd.armsZ (y : ℕ) T h₀ (y + h₀) (y + T) u
          + quadPart Bd.X (y + h₀) (Bd.l - (y + T)) (Bd.l - h₀) ∧
        quadPart Bd.X (y + h₀) (Bd.l - (y + T)) (Bd.l - h₀)
          = if T = 0 then -(B ((x₁ : ZMod b) + h₀) * -B x₁ + B ((x₁ : ZMod b) + h₀) * -B h₀
              + -B x₁ * -B h₀) else 0 := by
    intro Bd L y yp fit ey
    have ndvd : ∀ i : ℕ, (i : ZMod b) ≠ 0 → ¬b ∣ i := fun i ne d =>
      ne ((ZMod.natCast_eq_zero_iff i b).2 d)
    have n1 : (y : ZMod b) + h₀ ≠ 0 := by rwa [ey]
    have n2 : (y : ZMod b) + T ≠ c := by rwa [ey]
    have dI : ∀ z : ℕ, z < Bd.l → (z : ZMod b) ≠ 0 → Bd.arm 0 z = B z := fun z zl ne =>
      L.diag z (Nat.pos_of_ne_zero fun q => ne (by rw [q, Nat.cast_zero])) zl fun _ => ndvd z ne
    have dC : ∀ z : ℕ, 0 < z → z < Bd.l → (c = 0 → (z : ZMod b) ≠ 0) →
        Bd.arm 0 (Bd.l - z) = -B z := by
      intro z z0 zl ne
      have q : ((Bd.l - z : ℕ) : ZMod b) = c - z := by rw [Nat.cast_sub zl.le, L.span]
      rw [L.diag _ (by omega) (by omega) (fun c0 => ndvd _ (by
        rw [q, c0, Nat.cast_zero, zero_sub]
        exact neg_ne_zero.2 (ne c0))), q, L.odd]
    have JC : c = 0 → ((y + T : ℕ) : ZMod b) ≠ 0 := by
      intro c0 z
      refine n2 ?_
      rw [c0, Nat.cast_zero, ← Nat.cast_add]
      exact z
    refine ⟨?_, ?_⟩
    · have ex : Bd.deriv (y + h₀) (Bd.l - (y + T)) (Bd.l - h₀)
          = ∑ u ∈ range (Bd.l + 1), Bd.armsZ (y : ℕ) T h₀ (y + h₀) (y + T) u
            + quadPart Bd.X (y + h₀) (Bd.l - (y + T)) (Bd.l - h₀) :=
        Bd.ordered_armsZ (by rw [L.zero]; push_cast; ring) (by push_cast; ring) (by omega)
          (by omega) h0 (by omega) (by rw [L.zero]; omega)
      have arm0 : Bd.armsZ (y : ℕ) T h₀ (y + h₀) (y + T) 0
          = (B ((y : ZMod b) + h₀) - B h₀) * Bd.ent y (y + T : ℕ)
            + (B ((y : ZMod b) + T) + B h₀) * Bd.ent (y + h₀ : ℕ) (y + h₀ + T : ℕ)
            - B ((y : ZMod b) + T) * Bd.ent ((h₀ : ℤ) - T) h₀
            - B ((y : ZMod b) + h₀) * Bd.ent ((Bd.l : ℤ) - h₀) ((Bd.l : ℤ) - h₀ + T) := by
        unfold Board.armsZ
        rw [dI (y + h₀) (by omega) (by rwa [Nat.cast_add]), dC h₀ h0 (by omega) hne,
          dC (y + T) (by omega) (by omega) JC, Nat.cast_add, Nat.cast_add]
        rw [L.zero]
        push_cast
        simp only [sub_zero, add_zero, add_right_comm (y : ℤ) (T : ℤ) (h₀ : ℤ)]
        ring
      rw [ex, range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos _), Nat.zero_add, arm0, ey]
    · split_ifs with T0
      swap
      · exact Bd.quadPart_eq_zero (by rw [L.zero]; omega)
      rw [Bd.quadPart_eq_arms (m := 0) (by rw [L.zero]; omega), sum_range_one, Nat.sub_self, T0,
        Nat.add_zero, dI (y + h₀) (by omega) (by rwa [Nat.cast_add]),
        dC y yp (by omega) (fun c0 => by
          have := JC c0
          rwa [T0, Nat.add_zero] at this),
        dC h₀ h0 (by omega) hne, Nat.cast_add, ey]
  obtain ⟨d1, q1⟩ := domain B₁ L₁ x₁ x0 fit₁ rfl
  obtain ⟨d2, q2⟩ := domain B₂ L₂ x₂ y0 fit₂ e.symm
  rw [d1, d2, q1, q2, higher] at deriv
  linear_combination deriv + opening + closing

end SkewExistenceAyb.CutDomains
