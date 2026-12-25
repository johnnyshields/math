/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/DivisorWordBounds.lean (cited tensor)
import SkewRestorationTensor.DivisorBounds
import SkewRestorationClock.Words.Transform

/-!
# Divisor bounds from two readings

Repeated first-window upper bounds in both closed-word readings give the upper and lower
seat sets used in `lem:divisor-test`.  The true initial and terminal caps are included.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

/-- Occupied labeled residues in the first `g` sites. -/
def firstSeats (B : Diagram) (g : ℕ) : Finset (Label × ℕ) :=
  (Finset.univ ×ˢ Finset.range g).filter fun a => support (wordX B) (wordY B) a.1 a.2 = 1

/-- Reflection of a labeled residue under the half-turn reading. -/
def reflectSeat (N g : ℕ) (a : Label × ℕ) : Label × ℕ :=
  (a.1.swap, (N - a.2) % g)

/-- Reflecting twice returns a labeled residue when every phase occurs. -/
theorem reflectSeat_involutive {N g : ℕ} (hg : 0 < g) (hN : g ≤ N + 1)
    {a : Label × ℕ} (ha : a.2 < g) :
    reflectSeat N g (reflectSeat N g a) = a := by
  obtain ⟨l, r⟩ := a
  have hrN : r ≤ N := by omega
  have hmod : (N - r) % g ≤ N := by
    have := Nat.mod_lt (N - r) hg
    omega
  have href := refl_mod (m := N) (p := g) (i := N - r) (r := (N - r) % g)
    (by omega) hmod (by simp)
  rw [Nat.sub_sub_self hrN, Nat.mod_eq_of_lt ha] at href
  simp only [reflectSeat, Label.swap_swap, Prod.mk.injEq, true_and]
  exact href.symm

/-- The support labels are complemented and exchanged under half-turn. -/
theorem support_rotate_complement {B : Diagram} (hB : IsConnectedSkew B)
    (l : Label) {k : ℕ} (hk : k ≤ span B) :
    support (wordX (rotate B)) (wordY (rotate B)) l.swap (span B - k) =
      1 - support (wordX B) (wordY B) l k := by
  cases l <;> simp only [Label.swap, support]
  · rw [wordY_rotate hB (by omega), Nat.sub_sub_self hk]
    ring
  · rw [wordX_rotate hB (by omega), Nat.sub_sub_self hk]

/-- A two-stage first-window bound propagates to the full closed word. -/
theorem support_le_first_divisor {B : Diagram} {p g : ℕ}
    (hdvd : g ∣ p) (hp : 0 < p)
    (hperiod : ∀ l k, k ≤ span B →
      support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % p))
    (hfirst : ∀ l k, k < p → k ≤ span B →
      support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % g))
    (l : Label) {k : ℕ} (hk : k ≤ span B) :
    support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % g) := by
  have h1 := hperiod l k hk
  have h2 := hfirst l (k % p) (Nat.mod_lt _ hp) (by
    have := Nat.mod_le k p
    omega)
  rw [Nat.mod_mod_of_dvd _ hdvd] at h2
  exact h1.trans h2

/-- The two labeled residue classes on one period. -/
def seatUniverse (g : ℕ) : Finset (Label × ℕ) :=
  Finset.univ ×ˢ Finset.range g

/-- The lower seats are the complement of the reflected reverse upper seats. -/
def reverseLowerSeats (B : Diagram) (g : ℕ) : Finset (Label × ℕ) :=
  seatUniverse g \ (firstSeats (rotate B) g).image (reflectSeat (span B) g)

/-- Every reflected reverse seat is a labeled residue in the same period. -/
theorem reflected_firstSeats_subset {B : Diagram} {g : ℕ} (hg : 0 < g) :
    (firstSeats (rotate B) g).image (reflectSeat (span B) g) ⊆ seatUniverse g := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
  simp [seatUniverse, reflectSeat, Nat.mod_lt _ hg]

/-- Reflection preserves the number of first-window seats. -/
theorem card_reflected_firstSeats {B : Diagram} {g : ℕ}
    (hg : 0 < g) (hN : g ≤ span B + 1) :
    ((firstSeats (rotate B) g).image (reflectSeat (span B) g)).card =
      (firstSeats (rotate B) g).card := by
  apply Finset.card_image_iff.mpr
  intro a ha b hb hab
  have ha' : a.2 < g := by
    have := (Finset.mem_filter.mp ha).1
    simpa [firstSeats] using this
  have hb' : b.2 < g := by
    have := (Finset.mem_filter.mp hb).1
    simpa [firstSeats] using this
  have h := congrArg (reflectSeat (span B) g) hab
  rw [reflectSeat_involutive hg hN ha', reflectSeat_involutive hg hN hb'] at h
  exact h

/-- A reverse upper support of size `g + 1` leaves exactly `g - 1` lower seats. -/
theorem card_reverseLowerSeats {B : Diagram} {g : ℕ}
    (hg : 0 < g) (hN : g ≤ span B + 1)
    (hcard : (firstSeats (rotate B) g).card = g + 1) :
    (reverseLowerSeats B g).card = g - 1 := by
  have hlabel : Fintype.card Label = 2 := by decide
  have huniv : (seatUniverse g).card = 2 * g := by
    simp [seatUniverse, Finset.card_product, hlabel]
  unfold reverseLowerSeats
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (reflected_firstSeats_subset hg),
    card_reflected_firstSeats hg hN, hcard, huniv]
  omega

/-- Two-reading upper bounds supply the fixed upper and lower labeled-seat bounds. -/
theorem two_reading_seat_bounds {B : Diagram} {p g : ℕ}
    (hB : IsConnectedSkew B) (hp : 0 < p) (hg : 0 < g)
    (hN : g ≤ span B + 1) (hdvd : g ∣ p)
    (hperiod : ∀ l k, k ≤ span B →
      support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % p))
    (hfirst : ∀ l k, k < p → k ≤ span B →
      support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % g))
    (hperiodR : ∀ l k, k ≤ span (rotate B) →
      support (wordX (rotate B)) (wordY (rotate B)) l k ≤
        support (wordX (rotate B)) (wordY (rotate B)) l (k % p))
    (hfirstR : ∀ l k, k < p → k ≤ span (rotate B) →
      support (wordX (rotate B)) (wordY (rotate B)) l k ≤
        support (wordX (rotate B)) (wordY (rotate B)) l (k % g)) :
    (∀ l k, k ≤ span B → support (wordX B) (wordY B) l k = 1 →
      (l, k % g) ∈ firstSeats B g) ∧
    (∀ l r, (l, r) ∈ reverseLowerSeats B g → ∀ k, k ≤ span B → k % g = r →
      support (wordX B) (wordY B) l k = 1) := by
  constructor
  · intro l k hk hone
    have hbound := support_le_first_divisor hdvd hp hperiod hfirst l hk
    have hr : k % g ≤ span B := by
      have := Nat.mod_lt k hg
      omega
    have hbinary := support_binary (closedWord_wordX_wordY hB) l hr
    have hseat : support (wordX B) (wordY B) l (k % g) = 1 := by omega
    simp [firstSeats, Nat.mod_lt _ hg, hseat]
  · intro l r hl k hk hkr
    have hl' := Finset.mem_sdiff.mp hl
    have hr : r < g := by
      have := hl'.1
      simpa [seatUniverse] using this
    have hrN : r ≤ span B := by omega
    have hflip := refl_mod (m := span B) (p := g) (i := k) (r := r)
      hk hrN (by rw [hkr, Nat.mod_eq_of_lt hr])
    have hbnot : reflectSeat (span B) g (l, r) ∉ firstSeats (rotate B) g := by
      intro hb
      apply hl'.2
      exact Finset.mem_image.mpr ⟨reflectSeat (span B) g (l, r), hb,
        reflectSeat_involutive hg hN hr⟩
    have hrphase : (span B - k) % g ≤ span (rotate B) := by
      rw [span_rotate]
      have := Nat.mod_lt (span B - k) hg
      omega
    have hbinary := support_binary (closedWord_wordX_wordY (isConnectedSkew_rotate hB))
      l.swap hrphase
    have hzero : support (wordX (rotate B)) (wordY (rotate B)) l.swap
        ((span B - k) % g) = 0 := by
      rcases hbinary with hzero | hone
      · exact hzero
      · exfalso
        apply hbnot
        simp [firstSeats, reflectSeat, ← hflip, Nat.mod_lt _ hg, hone]
    have hbound := support_le_first_divisor hdvd hp hperiodR hfirstR l.swap
      (k := span B - k) (by rw [span_rotate]; omega)
    have hcomp := support_rotate_complement hB l hk
    have hbinaryB := support_binary (closedWord_wordX_wordY hB) l hk
    omega

/-- Two-reading window bounds and first-window counts give a proper divisor-pitch chart. -/
theorem divisor_chart_of_two_reading_bounds {B : Diagram} {p g : ℕ}
    (hB : IsConnectedSkew B) (hp : 0 < p) (hg : 2 ≤ g)
    (hN : 2 * g ≤ span B) (hdvd : g ∣ p)
    (hcard : (firstSeats B g).card = g + 1)
    (hcardR : (firstSeats (rotate B) g).card = g + 1)
    (hperiod : ∀ l k, k ≤ span B →
      support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % p))
    (hfirst : ∀ l k, k < p → k ≤ span B →
      support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % g))
    (hperiodR : ∀ l k, k ≤ span (rotate B) →
      support (wordX (rotate B)) (wordY (rotate B)) l k ≤
        support (wordX (rotate B)) (wordY (rotate B)) l (k % p))
    (hfirstR : ∀ l k, k < p → k ≤ span (rotate B) →
      support (wordX (rotate B)) (wordY (rotate B)) l k ≤
        support (wordX (rotate B)) (wordY (rotate B)) l (k % g)) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = g ∧
      χ.ω.width = span B % g ∧ span χ.D = span B / g ∧
      span χ.ω.E = g + span B % g ∧ χ.D.card < B.card ∧ χ.ω.E.card < B.card := by
  have hN' : g ≤ span B + 1 := by omega
  have hb := two_reading_seat_bounds hB hp (by omega) hN' hdvd
    hperiod hfirst hperiodR hfirstR
  apply chart_of_divisor_bounds hB hg hN (firstSeats B g) (reverseLowerSeats B g)
    hcard (card_reverseLowerSeats (by omega) hN' hcardR) _ hb.2 hb.1
  intro a ha
  have h := (Finset.mem_sdiff.mp ha).1
  simpa [seatUniverse] using h

/-- The same criterion applies to a one-copy inner of span `p + w`. -/
theorem one_copy_chart_of_two_reading_bounds {B : Diagram} {p g w : ℕ}
    (hB : IsConnectedSkew B) (hg : 2 ≤ g) (hgp : g < p) (hdvd : g ∣ p)
    (hspan : span B = p + w)
    (hcard : (firstSeats B g).card = g + 1)
    (hcardR : (firstSeats (rotate B) g).card = g + 1)
    (hperiod : ∀ l k, k ≤ span B →
      support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % p))
    (hfirst : ∀ l k, k < p → k ≤ span B →
      support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % g))
    (hperiodR : ∀ l k, k ≤ span (rotate B) →
      support (wordX (rotate B)) (wordY (rotate B)) l k ≤
        support (wordX (rotate B)) (wordY (rotate B)) l (k % p))
    (hfirstR : ∀ l k, k < p → k ≤ span (rotate B) →
      support (wordX (rotate B)) (wordY (rotate B)) l k ≤
        support (wordX (rotate B)) (wordY (rotate B)) l (k % g)) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = g ∧
      χ.ω.width = span B % g ∧ span χ.D = span B / g ∧
      span χ.ω.E = g + span B % g ∧ χ.D.card < B.card ∧ χ.ω.E.card < B.card := by
  apply divisor_chart_of_two_reading_bounds hB (by omega) hg _ hdvd hcard hcardR
    hperiod hfirst hperiodR hfirstR
  rw [hspan]
  exact one_copy_two_periods (by omega) hgp hdvd

end SkewRestorationTensor
