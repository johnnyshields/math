/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.UnequalMarkExit
import SkewRestorationClock.WideCycles

/-!
# The actual closed-word reading in the wide band

The upper comparison uses both actual closed words on `[0,p+w]`.
At every lower nonport, Euclidean division is a read of the complete
marked composite, not of a periodically extended exterior.
-/

namespace SkewRestorationClock

open SkewGluing MarkedInner

/-- The exact nonport compiler and noncontact comparison for one closed word. -/
structure WideWordRead (p q w : ℤ) (full native : ℤ → ℤ) (ports contacts : Finset ℤ) : Prop where
  copy : ∀ x, 0 ≤ x → x ≤ p + w → x % q ∉ ports → full x = native (x % q)
  compare : ∀ x, 0 ≤ x → x ≤ w → x ∉ contacts → full (p + x) = full x

private theorem closed_read_translate {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) {x : ℤ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ (SkewGluing.span D : ℤ)) :
    Xw (SkewGluing.translate v D) x = Xw D x ∧
      Yw (SkewGluing.translate v D) x = Yw D x := by
  by_cases hz : x = 0
  · simp [Xw, Yw, hz]
  by_cases ht : x = (SkewGluing.span D : ℤ)
  · simp [Xw, Yw, span_translate, ht]
  simp only [Xw, Yw, span_translate, hz, ht, ite_false]
  exact ⟨wordB_translate hD v (by omega) (by omega),
    wordA_translate hD v (by omega) (by omega)⟩

/-- The actual supplied lower composite gives the complete row and column
nonport reads, and the actual upper mark gives their contact exceptions. -/
theorem actual_wide_word_reads {ω η : MarkedInner} (hω : ω.IsLegalNonempty) (hη : η.IsLegal)
    {A : Diagram} (hA : IsConnectedSkew A) (hq : 2 ≤ η.period)
    {v : ℤ × ℤ} (hE : ω.E = SkewGluing.translate v (η.compose A))
    {s t S T : ℤ} (hlo : η.HasPhases s t) (hhi : ω.IsPhases S T) :
    WideWordRead ω.period η.period ω.widthZ (Xw ω.E) (Xw η.E)
      (holesB η.case s t) (holesB ω.case S T) ∧
    WideWordRead ω.period η.period ω.widthZ (Yw ω.E) (Yw η.E)
      (holesA η.case s t) (holesA ω.case S T) := by
  have hq₀ : 0 < η.period := by omega
  have hSpan : SkewGluing.span ω.E = SkewGluing.span (η.compose A) := by rw [hE, span_translate]
  have hN := hω.span_eq
  have hM := MarkedInner.span_compose_Z hη hA
  have hu : η.widthZ < η.period := hη.2.2.1.2
  have copy (x : ℤ) (hx : 0 ≤ x) (hbound : x ≤ ω.period + ω.widthZ) :
      (x % η.period ∉ holesB η.case s t → Xw ω.E x = Xw η.E (x % η.period)) ∧
      (x % η.period ∉ holesA η.case s t → Yw ω.E x = Yw η.E (x % η.period)) := by
    let j := x / η.period
    let a := x % η.period
    have hj₀ : 0 ≤ j := Int.ediv_nonneg hx hq₀.le
    have ha : 0 ≤ a ∧ a < η.period :=
      ⟨Int.emod_nonneg _ hq₀.ne', Int.emod_lt_of_pos _ hq₀⟩
    have he : x = j * η.period + a := by
      simpa only [j, a, mul_comm] using (Int.mul_ediv_add_emod x η.period).symm
    have hbound' : x ≤ SkewGluing.span (η.compose A) := by omega
    have hj₁ : j ≤ SkewGluing.span A := by
      by_contra! h
      have hm := mul_le_mul_of_nonneg_right (show (SkewGluing.span A : ℤ) + 1 ≤ j by omega)
        hq₀.le
      rw [add_mul, one_mul] at hm
      omega
    have hl := nonport_closed_words hη hA hq hlo ⟨hj₀, hj₁⟩ ha (by rwa [← he])
    rw [← he] at hl
    have ht := closed_read_translate (hη.isConnectedSkew_compose hA) v hx hbound'
    rw [hE]
    exact ⟨fun hn => ht.1.trans (hl.1 hn), fun hn => ht.2.trans (hl.2 hn)⟩
  refine ⟨⟨fun x hx hbound hport => (copy x hx hbound).1 hport, ?_⟩,
    ⟨fun x hx hbound hport => (copy x hx hbound).2 hport, ?_⟩⟩
  · intro x hx hbound hcontact
    have h := (actual_mark_comparison hω hhi hx hbound).1
    have hz : upperRowChange ω.case S T x = 0 := by
      cases hc : ω.case <;> simp [hc, holesB, upperRowChange, seat] at hcontact ⊢ <;> omega
    rw [hz] at h
    exact sub_eq_zero.mp h
  · intro x hx hbound hcontact
    have h := (actual_mark_comparison hω hhi hx hbound).2
    have hz : upperColChange ω.case S T x = 0 := by
      cases hc : ω.case <;> simp [hc, holesA, upperColChange, seat] at hcontact ⊢ <;> omega
    rw [hz] at h
    exact sub_eq_zero.mp h

/-- Each upper word has at most two actual contacts. -/
theorem upper_contact_card_le_two (cs : AttachCase) (S T : ℤ) :
    (holesB cs S T).card ≤ 2 ∧ (holesA cs S T).card ≤ 2 := by
  cases cs
  · exact ⟨by simp [holesB], by simp [holesA]⟩
  · exact ⟨by simp [holesB], by simp [holesA]⟩
  · exact ⟨Finset.card_le_two, by simp [holesA]⟩
  · exact ⟨by simp [holesB], Finset.card_le_two⟩

/-- In either ordinary reading each of the two upper words has one contact. -/
theorem upper_contact_card_le_one {cs : AttachCase} (h : ¬ cs.IsMixed) (S T : ℤ) :
    (holesB cs S T).card ≤ 1 ∧ (holesA cs S T).card ≤ 1 := by
  cases cs <;> simp_all [AttachCase.IsMixed, holesA, holesB]

/-- The weak wide bound, either with one contact per word or with two,
fixes every lower class that does not meet a projected lower port. -/
theorem WideWordRead.const_weak {p q w x y : ℤ} {full native : ℤ → ℤ}
    {ports contacts : Finset ℤ} (h : WideWordRead p q w full native ports contacts)
    (hp : 0 ≤ p) (hq : 0 < q)
    (hw : (contacts.card ≤ 1 ∧ q - 1 ≤ w) ∨ (contacts.card ≤ 2 ∧ 2 * q - 1 ≤ w))
    (hx : 0 ≤ x ∧ x < q) (hy : 0 ≤ y ∧ y < q)
    (hxy : x % (Int.gcd p q : ℤ) = y % (Int.gcd p q : ℤ))
    (hport : ∀ z ∈ ports, z % (Int.gcd p q : ℤ) ≠ x % (Int.gcd p q : ℤ)) :
    native x = native y := by
  rcases hw with ⟨hc, hw⟩ | ⟨hc, hw⟩
  · exact closed_window_native_const_weak full native hp hq (r := 1) (by decide)
      (by simpa only [Nat.cast_one, one_mul] using hw) hc hx hy hxy hport h.copy h.compare
  · exact closed_window_native_const_weak full native hp hq (r := 2) (by decide)
      (by exact_mod_cast hw) hc hx hy hxy hport h.copy h.compare

/-- The strong wide bound retains every lower edge avoiding ports at both ends. -/
theorem WideWordRead.edge_strong {p q w z : ℤ} {full native : ℤ → ℤ} {ports contacts : Finset ℤ}
    (h : WideWordRead p q w full native ports contacts) (hp : 0 ≤ p) (hq : 0 < q)
    {r : ℕ} (hcard : contacts.card ≤ r) (hw : ((r : ℤ) + 1) * q - 1 ≤ w)
    (hz : 0 ≤ z ∧ z < q) (hlo : z ∉ ports) (hhi : (p + z) % q ∉ ports) :
    native z = native ((p + z) % q) :=
  closed_window_native_edge_strong full native hp hq hw hcard hz hlo hhi h.copy h.compare

end SkewRestorationClock
