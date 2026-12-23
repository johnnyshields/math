/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateWalk3.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateWalk2

/-!
# The walk of the labeled union is strictly positive

Formalizes `shields-2026-skew-restoration-clock.tex`, `prop:private-period`: "The bilateral height walk of
the union has positive excess per period, say `m'`, and strictly positive prefixes from zero. Its
steps have size at most one" (and "the actual first `d` sites then fill it since their excess of
occupied bits over length is positive").

* `unionWalk A B d k = Σ_{j < k} ([j mod d ∈ A] + [j mod d ∈ B] - 1)`: the walk of the labeled union
  mod `d` (`A` the input mask, `B` the output mask), and `unionWalk_add`: its period `m' = |A| + |B| - d`.
* `unionWalk_pos_inp`, `unionWalk_pos_out`: for the masks of a cyclic strip (the input seat added to
  `A`, resp. the output seat to `B`) and `1 ≤ k ≤ d ≤ p`, the walk is positive.  The proof: the
  weak inequality `#{i ∈ I, i ≤ x} ≤ #{c ∈ C, c ≤ x}` (`weak_cyc`), strict before the seat
  (`not_tight_inp`, `not_tight_out`, from `û(0) ≠ 0`), and `+1` from the seat after it.
* `unionWalk_pos_all`: positivity of every prefix `k ≥ 1`, from the first period.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

/-- The height walk of the labeled union mod `d`: each site contributes `[j mod d ∈ A] +
[j mod d ∈ B] - 1`. -/
def unionWalk (A B : Finset ℕ) (d k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k, ((if j % d ∈ A then 1 else 0) + (if j % d ∈ B then 1 else 0) - 1)

theorem unionWalk_eq (A B : Finset ℕ) (d k : ℕ) :
    unionWalk A B d k = (((Finset.range k).filter fun j => j % d ∈ A).card : ℤ) +
      (((Finset.range k).filter fun j => j % d ∈ B).card : ℤ) - k := by
  unfold unionWalk
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  simp

/-- The walk is periodic up to the excess `m' = walk(d)` per period. -/
theorem unionWalk_add (A B : Finset ℕ) (d k : ℕ) :
    unionWalk A B d (d + k) = unionWalk A B d d + unionWalk A B d k := by
  unfold unionWalk
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_mod_left]

/-- Strict positivity of the first period gives strict positivity of every prefix. -/
theorem unionWalk_pos_all (A B : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (h : ∀ k, 1 ≤ k → k ≤ d → 0 < unionWalk A B d k) : ∀ k, 1 ≤ k → 0 < unionWalk A B d k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hkd : k ≤ d
    · exact h k hk hkd
    · obtain ⟨j, rfl⟩ : ∃ j, k = d + j := ⟨k - d, by omega⟩
      rw [unionWalk_add]
      have h1 := h d hd le_rfl
      have h2 := ih j (by omega) (by omega)
      omega

section Strip

variable {p : ℕ} {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {C I : Finset (Fin p)}

/-- A lower bound for the input mask: the selected phases below `k ≤ d`. -/
theorem card_A_ge {d k : ℕ} (hkd : k ≤ d) (A : Finset ℕ)
    (hA : ∀ c ∈ C, (c : ℕ) % d ∈ A) :
    (C.filter fun c : Fin p => (c : ℕ) < k).card ≤ ((Finset.range k).filter fun j => j % d ∈ A).card := by
  classical
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
  rw [Finset.mem_filter] at hc ⊢
  refine ⟨Finset.mem_range.mpr hc.2, ?_⟩
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hc.2 hkd)]
  have := hA c hc.1
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hc.2 hkd)] at this

/-- A lower bound for the output mask: the phases below `k ≤ d ≤ p` outside `I`. -/
theorem card_B_ge {d k : ℕ} (hkd : k ≤ d) (hdp : d ≤ p) (B : Finset ℕ)
    (hB : ∀ j : Fin p, j ∉ I → (j : ℕ) % d ∈ B) :
    k - (I.filter fun i : Fin p => (i : ℕ) < k).card ≤
      ((Finset.range k).filter fun j => j % d ∈ B).card := by
  classical
  have h1 : (Finset.range k \ (I.filter fun i : Fin p => (i : ℕ) < k).image Fin.val) ⊆
      (Finset.range k).filter fun j => j % d ∈ B := by
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hj.1, ?_⟩
    have hjp : j < p := by omega
    have hnI : (⟨j, hjp⟩ : Fin p) ∉ I := by
      intro hI
      exact hj.2 (Finset.mem_image.mpr ⟨⟨j, hjp⟩, Finset.mem_filter.mpr ⟨hI, hj.1⟩, rfl⟩)
    have := hB ⟨j, hjp⟩ hnI
    simpa using this
  have h2 := Finset.le_card_sdiff ((I.filter fun i : Fin p => (i : ℕ) < k).image Fin.val)
    (Finset.range k)
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h2
  exact h2.trans (Finset.card_le_card h1)

theorem card_A_ge_seat {d k : ℕ} (hkd : k ≤ d) (A : Finset ℕ) (hA : ∀ c ∈ C, (c : ℕ) % d ∈ A)
    (s : Fin p) (hsC : s ∉ C) (hsk : (s : ℕ) < k) (hsA : (s : ℕ) % d ∈ A) :
    (C.filter fun c : Fin p => (c : ℕ) < k).card + 1 ≤
      ((Finset.range k).filter fun j => j % d ∈ A).card := by
  classical
  have hT : (C.filter fun c : Fin p => (c : ℕ) < k).image Fin.val ⊆
      (Finset.range k).filter fun j => j % d ∈ A := by
    intro j hj
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_range.mpr hc.2, ?_⟩
    have := hA c hc.1
    exact this
  have hs : (s : ℕ) ∉ (C.filter fun c : Fin p => (c : ℕ) < k).image Fin.val := by
    intro h
    obtain ⟨c, hc, hcs⟩ := Finset.mem_image.mp h
    have : c = s := Fin.ext hcs
    exact hsC (this ▸ (Finset.mem_filter.mp hc).1)
  have h2 : insert (s : ℕ) ((C.filter fun c : Fin p => (c : ℕ) < k).image Fin.val) ⊆
      (Finset.range k).filter fun j => j % d ∈ A := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsk, hsA⟩
    · exact hT hj
  have h3 := Finset.card_le_card h2
  rw [Finset.card_insert_of_notMem hs, Finset.card_image_of_injective _ Fin.val_injective] at h3
  exact h3

theorem card_B_ge_seat {d k : ℕ} (hkd : k ≤ d) (hdp : d ≤ p) (B : Finset ℕ)
    (hB : ∀ j : Fin p, j ∉ I → (j : ℕ) % d ∈ B) (r : Fin p) (hrI : r ∈ I) (hrk : (r : ℕ) < k)
    (hrB : (r : ℕ) % d ∈ B) :
    k - (I.filter fun i : Fin p => (i : ℕ) < k).card + 1 ≤
      ((Finset.range k).filter fun j => j % d ∈ B).card := by
  classical
  set T := (I.filter fun i : Fin p => (i : ℕ) < k).image Fin.val with hT
  have hrT : (r : ℕ) ∈ T := Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hrI, hrk⟩, rfl⟩
  have h1 : insert (r : ℕ) (Finset.range k \ T) ⊆ (Finset.range k).filter fun j => j % d ∈ B := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrk, hrB⟩
    · rw [Finset.mem_sdiff, Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hj.1, ?_⟩
      have hjp : j < p := by omega
      have hnI : (⟨j, hjp⟩ : Fin p) ∉ I := by
        intro hI
        exact hj.2 (Finset.mem_image.mpr ⟨⟨j, hjp⟩, Finset.mem_filter.mpr ⟨hI, hj.1⟩, rfl⟩)
      have := hB ⟨j, hjp⟩ hnI
      simpa using this
  have hnot : (r : ℕ) ∉ Finset.range k \ T := fun h => (Finset.mem_sdiff.mp h).2 hrT
  have h2 := Finset.card_le_card h1
  rw [Finset.card_insert_of_notMem hnot] at h2
  have hcardT : T.card = (I.filter fun i : Fin p => (i : ℕ) < k).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  have h3 := Finset.le_card_sdiff T (Finset.range k)
  rw [Finset.card_range, hcardT] at h3
  omega

/-- **The first period of the walk is positive (input seat).** -/
theorem unionWalk_pos_inp (hp : 0 < p) (hL : IsPaddedInverse (phaseMat p jtSeries) L C I)
    (s : Fin p) (hsC : s ∉ C) {û : LambdaField⟦X⟧} (hû : û = cycSig L jtSeries s)
    (hû0 : constantCoeff û ≠ 0) {d : ℕ} (hdp : d ≤ p) :
    ∀ k, 1 ≤ k → k ≤ d →
      0 < unionWalk ((C.image fun c : Fin p => (c : ℕ) % d) ∪ {(s : ℕ) % d})
        ((Finset.univ.filter fun j : Fin p => j ∉ I).image fun j : Fin p => (j : ℕ) % d) d k := by
  classical
  intro k hk hkd
  rw [unionWalk_eq]
  obtain ⟨x, rfl⟩ : ∃ x, k = x + 1 := ⟨k - 1, by omega⟩
  have hA : ∀ c ∈ C, (c : ℕ) % d ∈ (C.image fun c : Fin p => (c : ℕ) % d) ∪ {(s : ℕ) % d} :=
    fun c hc => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
  have hB : ∀ j : Fin p, j ∉ I → (j : ℕ) % d ∈
      (Finset.univ.filter fun j : Fin p => j ∉ I).image fun j : Fin p => (j : ℕ) % d :=
    fun j hj => Finset.mem_image.mpr ⟨j, by simp [hj], rfl⟩
  have hweak := weak_cyc hL x
  have e1 : (C.filter fun c : Fin p => (c : ℕ) < x + 1) = C.filter fun c : Fin p => (c : ℕ) ≤ x :=
    Finset.filter_congr fun c _ => by omega
  have e2 : (I.filter fun c : Fin p => (c : ℕ) < x + 1) = I.filter fun c : Fin p => (c : ℕ) ≤ x :=
    Finset.filter_congr fun c _ => by omega
  have hBge := card_B_ge hkd hdp _ hB
  rw [e2] at hBge
  by_cases hsx : (s : ℕ) ≤ x
  · have hAge := card_A_ge_seat hkd _ hA s hsC (by omega)
      (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    rw [e1] at hAge
    omega
  · have hAge := card_A_ge hkd _ hA
    rw [e1] at hAge
    have hnt := not_tight_inp hp hL s hû hû0 (show x < (s : ℕ) by omega)
    have := lt_of_le_of_ne hweak hnt
    omega

/-- **The first period of the walk is positive (output seat).** -/
theorem unionWalk_pos_out (hp : 0 < p) (hL : IsPaddedInverse (phaseMat p jtSeries) L C I)
    (r : Fin p) {û : LambdaField⟦X⟧} (hû : û = cycSigOut L r)
    (hû0 : constantCoeff û ≠ 0) {d : ℕ} (hdp : d ≤ p) :
    ∀ k, 1 ≤ k → k ≤ d →
      0 < unionWalk (C.image fun c : Fin p => (c : ℕ) % d)
        (((Finset.univ.filter fun j : Fin p => j ∉ I).image fun j : Fin p => (j : ℕ) % d) ∪
          {(r : ℕ) % d}) d k := by
  classical
  intro k hk hkd
  rw [unionWalk_eq]
  obtain ⟨x, rfl⟩ : ∃ x, k = x + 1 := ⟨k - 1, by omega⟩
  have hrI := outseat_mem hp hL r hû hû0
  have hA : ∀ c ∈ C, (c : ℕ) % d ∈ C.image fun c : Fin p => (c : ℕ) % d :=
    fun c hc => Finset.mem_image.mpr ⟨c, hc, rfl⟩
  have hB : ∀ j : Fin p, j ∉ I → (j : ℕ) % d ∈
      ((Finset.univ.filter fun j : Fin p => j ∉ I).image fun j : Fin p => (j : ℕ) % d) ∪
        {(r : ℕ) % d} :=
    fun j hj => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, by simp [hj], rfl⟩)
  have hweak := weak_cyc hL x
  have e1 : (C.filter fun c : Fin p => (c : ℕ) < x + 1) = C.filter fun c : Fin p => (c : ℕ) ≤ x :=
    Finset.filter_congr fun c _ => by omega
  have e2 : (I.filter fun c : Fin p => (c : ℕ) < x + 1) = I.filter fun c : Fin p => (c : ℕ) ≤ x :=
    Finset.filter_congr fun c _ => by omega
  have hAge := card_A_ge hkd _ hA
  rw [e1] at hAge
  by_cases hrx : (r : ℕ) ≤ x
  · have hBge := card_B_ge_seat hkd hdp _ hB r hrI (by omega)
      (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    rw [e2] at hBge
    omega
  · have hBge := card_B_ge hkd hdp _ hB
    rw [e2] at hBge
    have hnt := not_tight_out hp hL r hû hû0 (show x < (r : ℕ) by omega)
    have := lt_of_le_of_ne hweak hnt
    omega

end Strip

section AnyStripWalk

variable {p : ℕ}

/-- The labeled union masks mod `d` of a strip (`A` the input label, `B` the output label), as in
`StripTmpl`: the input seat is added to `A`, the output seat to `B`. -/
noncomputable def StripMasks : AnyStrip LambdaField p jtSeries → ℕ → Finset ℕ × Finset ℕ
  | .inp S, d => ((S.C.image fun k : Fin p => (k : ℕ) % d) ∪ {(S.s : ℕ) % d},
      (Finset.univ.filter fun k : Fin p => k ∉ S.I).image fun k : Fin p => (k : ℕ) % d)
  | .out S, d => (S.C.image fun k : Fin p => (k : ℕ) % d,
      ((Finset.univ.filter fun k : Fin p => k ∉ S.I).image fun k : Fin p => (k : ℕ) % d) ∪
        {(S.r : ℕ) % d})

theorem StripTmpl_iff (S : AnyStrip LambdaField p jtSeries) (d : ℕ) :
    StripTmpl S d ↔ (StripMasks S d).1.card + (StripMasks S d).2.card = d + 1 := by
  cases S <;> rfl

theorem StripMasks_lt (S : AnyStrip LambdaField p jtSeries) {d : ℕ} (hd : 0 < d) :
    (∀ a ∈ (StripMasks S d).1, a < d) ∧ ∀ b ∈ (StripMasks S d).2, b < d := by
  cases S with
  | inp S' =>
    constructor
    · intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h; exact Nat.mod_lt _ hd
      · rw [Finset.mem_singleton.mp h]; exact Nat.mod_lt _ hd
    · intro b hb
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hb; exact Nat.mod_lt _ hd
  | out S' =>
    constructor
    · intro a ha
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha; exact Nat.mod_lt _ hd
    · intro b hb
      rcases Finset.mem_union.mp hb with h | h
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h; exact Nat.mod_lt _ hd
      · rw [Finset.mem_singleton.mp h]; exact Nat.mod_lt _ hd

/-- **Strict positivity of every prefix of the walk of a strip's union** (`prop:private-period`,
"strictly positive prefixes from zero"): from the invertible constant square and `û(0) ≠ 0`. -/
theorem stripWalk_pos (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {d : ℕ} (hd : 0 < d)
    (hdp : d ≤ p) :
    ∀ k, 1 ≤ k → 0 < unionWalk (StripMasks S d).1 (StripMasks S d).2 d k := by
  cases S with
  | inp S' =>
    exact unionWalk_pos_all _ _ hd (unionWalk_pos_inp hp S'.hL S'.s S'.hs rfl (S'.û_const_ne hp) hdp)
  | out S' =>
    exact unionWalk_pos_all _ _ hd (unionWalk_pos_out hp S'.hL S'.r rfl (S'.û_const_ne hp) hdp)

theorem card_filter_range_eq (A : Finset ℕ) {d : ℕ} (hA : ∀ a ∈ A, a < d) :
    ((Finset.range d).filter fun j => j % d ∈ A) = A := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, h⟩; rwa [Nat.mod_eq_of_lt hj] at h
  · intro h
    have := hA j h
    exact ⟨this, by rwa [Nat.mod_eq_of_lt this]⟩

/-- **The excess `m' = |A| + |B| - d` of the union is positive.** -/
theorem stripMasks_excess_pos (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {d : ℕ}
    (hd : 0 < d) (hdp : d ≤ p) :
    d + 1 ≤ (StripMasks S d).1.card + (StripMasks S d).2.card := by
  have h := stripWalk_pos hp S hd hdp d hd
  rw [unionWalk_eq, card_filter_range_eq _ (StripMasks_lt S hd).1,
    card_filter_range_eq _ (StripMasks_lt S hd).2] at h
  omega

end AnyStripWalk

end SkewRestorationClock.Domino
