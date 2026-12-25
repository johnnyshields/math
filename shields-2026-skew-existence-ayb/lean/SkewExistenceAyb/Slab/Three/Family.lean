/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Family
import SkewExistenceAyb.Slab.Three.Row

/-!
# The family of slab comparisons, one slab from the ends

As `Slab.Signed.Family`, over `Three.SlabDomains`, with the rows of the compared windows located
in the range `[min (c - e) 0, n + b)`.
-/

namespace SkewExistenceAyb.Slab.Three

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

variable {α : Type*} {n b c d e φ D D' : ℕ}

/-! ## The row of one member, from the domains -/

variable {F G F' G' : α → Diagram} {l l' p p' : α → ℕ}
  {h : ∀ a, Coequal (F a) (G a) (l a)} {h' : ∀ a, Coequal (F' a) (G' a) (l' a)}
  {hreach : ∀ a i j, i + j + e < l a → SkewExistenceAyb.ent (h a).xM i j = 0}
  {hreach' : ∀ a i j, i + j + e < l' a → SkewExistenceAyb.ent (h' a).xM i j = 0}

/-- **`FamilyRows` from the domains** of the member `a₀` (`e ≤ c`). -/
theorem subtracted_of_domains [NeZero b] {Q : ℕ → ZMod b → HField}
    (hQ : SlabLists b d c e Q) (w : ∀ a, Window (h a).left (h a).span_left (p a) n)
    (w' : ∀ a, Window (h' a).left (h' a).span_left (p' a) n) (a₀ : α)
    (S : ∀ a, SlabDomains (h a) (h' a) (hreach a) (hreach' a) b c D n (p a) (p' a) Q)
    (T : ∀ a, SlabDomains (h a).rot (h' a).rot (reach_rot (hreach a)) (reach_rot (hreach' a))
      b c D n (l a - (p a + n + 1)) (l' a - (p' a + n + 1)) fun u s => -Q u s)
    (c0 : 0 < c) (hcb : c < b) (heD : e < D) (hcD : c < D) (hDb : D ∣ b)
    (blank : ∀ u < b, ∀ v : ℕ, u < v → v + c ≤ e → Q u (-(v : ZMod b)) = 0)
    (phase : ∀ a, ((p a + 1 : ℕ) : ZMod b) = φ) (phase' : ∀ a, ((p' a + 1 : ℕ) : ZMod b) = φ)
    (hrange : ∀ x : Corner n c d φ, 0 < φ + x.1.val ∧ φ + x.1.val < b)
    (full : b ≤ φ + n) (start : φ ≤ c + 1)
    (outside : ∀ i j : ℤ, (c : ℤ) - D < j - i → j - i ≤ c → ¬(0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < n) →
      (min ((c : ℤ) - e) 0 ≤ i ∧ i < n + b ∧ (((p a₀ : ℤ) + 1 + i : ℤ) : ZMod b) ≠ 0) ∨
        (min ((c : ℤ) - e) 0 ≤ (n : ℤ) - 1 - j ∧ (n : ℤ) - 1 - j < n + b ∧ (((p a₀ : ℤ) + 1 + j
            : ℤ) : ZMod b)
            ≠ c) →
      ((h a₀).board e (hreach a₀)).ent ((p a₀ : ℤ) + 1 + i) ((p a₀ : ℤ) + 1 + j)
          - ((h' a₀).board e (hreach' a₀)).ent ((p' a₀ : ℤ) + 1 + i) ((p' a₀ : ℤ) + 1 + j) ≠ 0 →
      ∃ (a : α) (I J : Fin n) (q : ℤ), (I : ℤ) = i - q * b ∧ (J : ℤ) = j - q * b ∧
        ((h a₀).board e (hreach a₀)).ent ((p a₀ : ℤ) + 1 + i) ((p a₀ : ℤ) + 1 + j)
          - ((h' a₀).board e (hreach' a₀)).ent ((p' a₀ : ℤ) + 1 + i) ((p' a₀ : ℤ) + 1 + j)
          = (wK (w a) - wK (w' a)) I J) :
    FamilyRows e D' Q w w' d c φ D a₀ := by
  classical
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hDb' : D ≤ b := Nat.le_of_dvd hb hDb
  have hcD' : c % D = c := Nat.mod_eq_of_lt hcD
  -- the difference of the two domains, in the coordinates of the compared windows
  set Δ : ℤ → ℤ → HField := fun i j =>
    ((h a₀).board e (hreach a₀)).ent ((p a₀ : ℤ) + 1 + i) ((p a₀ : ℤ) + 1 + j)
      - ((h' a₀).board e (hreach' a₀)).ent ((p' a₀ : ℤ) + 1 + i) ((p' a₀ : ℤ) + 1 + j) with hΔ
  have inwin : ∀ i j : ℕ, i < n → j < n → Δ i j = diffAt (w a₀) (w' a₀) i j := by
    intro i j hi hj
    have := (w a₀).le
    have := (w' a₀).le
    have val : ∀ {m q : ℕ} {E E₀ : Diagram} {g : Coequal E E₀ m}
        {gr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g.xM i j = 0}
        (v : Window g.left g.span_left q n), q + n ≤ m →
        (g.board e gr).ent ((q : ℤ) + 1 + i) ((q : ℤ) + 1 + j) = wK v ⟨i, hi⟩ ⟨j, hj⟩ := by
      intro m q E E₀ g gr v hq
      change cint (SkewExistenceAyb.ent (cM g.left g.span_left)) _ ((m : ℤ) - _)
        = SkewExistenceAyb.ent (cM g.left g.span_left) (q + 1 + i) (m - (q + 1 + j))
      unfold cint
      rw [ite_eq_left (by omega), show ((q : ℤ) + 1 + i).toNat = q + 1 + i by omega,
        show ((m : ℤ) - ((q : ℤ) + 1 + j)).toNat = m - (q + 1 + j) by omega]
    simp only [hΔ]
    rw [val (w a₀) (by omega), val (w' a₀) (by omega)]
    exact (diffAt_val (w a₀) (w' a₀) ⟨i, hi⟩ ⟨j, hj⟩).symm
  have locate : ∀ i j : ℤ, (c : ℤ) - D < j - i → j - i ≤ c →
      (min ((c : ℤ) - e) 0 ≤ i ∧ i < n + b ∧ (((p a₀ : ℤ) + 1 + i : ℤ) : ZMod b) ≠ 0) ∨
        (min ((c : ℤ) - e) 0 ≤ (n : ℤ) - 1 - j ∧ (n : ℤ) - 1 - j < n + b ∧ (((p a₀ : ℤ) + 1 + j
            : ℤ) : ZMod b)
            ≠ c) →
      Δ i j ≠ 0 → ∃ (a : α) (I J : Fin n) (q : ℤ), (I : ℤ) = i - q * b ∧ (J : ℤ) = j - q * b ∧
        Δ i j = (wK (w a) - wK (w' a)) I J := by
    intro i j ilo hij side ne
    by_cases inw : 0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < n
    swap
    · exact outside i j ilo hij inw side ne
    obtain ⟨i', rfl⟩ : ∃ k : ℕ, i = k := ⟨i.toNat, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, by omega⟩
    have hi : i' < n := by omega
    have hj : j' < n := by omega
    exact ⟨a₀, ⟨i', hi⟩, ⟨j', hj⟩, 0, by simp, by simp,
      (inwin i' j' hi hj).trans (diffAt_val (w a₀) (w' a₀) ⟨i', hi⟩ ⟨j', hj⟩)⟩
  set π : ZMod b →+* ZMod D := ZMod.castHom hDb (ZMod D) with hπ
  have hπv : ∀ v : ZMod b, ((v.val : ℕ) : ZMod D) = π v := fun v => by
    rw [hπ, ZMod.castHom_apply, ZMod.natCast_val]
  have lc : (l a₀ : ZMod b) = c := by
    obtain ⟨q, hq⟩ := (S a₀).cuts.form
    rw [hq]
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add]
  intro i hi k hk0 hkD
  have corner : ∀ x : Corner n c d φ, (i = Sum.inl x ∨ i = Sum.inr x) → D ∣ φ + x.1.val := by
    rintro x (e' | e') <;> rw [e'] at hi
    · exact hi
    · have h1 := hrange x
      have h2 : D ∣ b - (φ + x.1.val) := hi
      have := Nat.dvd_sub hDb h2
      rwa [show b - (b - (φ + x.1.val)) = φ + x.1.val by omega] at this
  set z : ℕ → HField := fun u => if u ≤ k then famResp (w a₀) (w' a₀) i (k - u) else 0 with hz
  -- the rows at the allowed residues, with their second coefficients
  have main : ∃ m : ℕ → ZMod b → HField,
      (∀ u ≤ k, ∀ s : ZMod b, m u s ≠ 0 → ∃ (a' : α) (I J : Fin n),
        m u s = (wK (w a') - wK (w' a')) I J ∧
        J.val + (k - u) = I.val + c ∧
        Placed φ c D (((s + (k : ZMod b)).val : ℕ) : ZMod D) i I J) ∧
      ∀ s : ZMod b, s + (famCol b i : ZMod b) + k ≠ 0 →
        (∀ j, j + max 1 (c - e) ≤ k → s ≠ (((c : ℤ) - e - k + j : ℤ) : ZMod b)) →
        0 = ∑ u ∈ range (k + 1), (z u * (Q u (s + ((famCol b i : ZMod b) + k - u)) - Q u s)
          + m u s * (Q u ((famCol b i : ZMod b) + c - e) + Q u s)) := by
    set arc : ZMod b → Prop := fun s => s + (famCol b i : ZMod b) + k ≠ 0 ∧
      ∀ j, j + max 1 (c - e) ≤ k → s ≠ (((c : ℤ) - e - k + j : ℤ) : ZMod b) with harc
    have bounds : ∀ X₀ : ℕ, 0 < X₀ → X₀ < b → D ∣ X₀ → e < X₀ ∧ X₀ + k < b ∧ k + c < b + e := by
      intro X₀ h0 h1 dv
      have h2 : D ≤ X₀ := Nat.le_of_dvd h0 dv
      have h3 : D ≤ b - X₀ := Nat.le_of_dvd (by omega) (Nat.dvd_sub hDb dv)
      omega
    rcases i with x | x
    · have hx := hrange x
      have dx := corner x (Or.inl rfl)
      obtain ⟨b1, b2, b3⟩ := bounds _ hx.1 hx.2 dx
      have row : ∀ s, arc s → _ := fun s hs =>
        row_at (x := x.1.val) (k := k) (X := ((φ + x.1.val : ℕ) : ZMod b)) (s := s) hQ (S a₀) c0 hcb
          heD hDb' blank x.2.2 hkD
          (by rw [Nat.cast_add, phase a₀, Nat.cast_add])
          (by rw [Nat.cast_add, phase' a₀, Nat.cast_add]) (X₀ := φ + x.1.val) rfl b1 b2 b3 hs.1
          hs.2
      set τ : (s : ZMod b) → arc s → ℕ := fun s hs => (row s hs).choose with hτ
      set m : ℕ → ZMod b → HField := fun u s => if hs : arc s then
          Δ ((x.1.val : ℤ) + k + τ s hs - e) ((x.1.val : ℤ) + k + τ s hs - e + c - k + u)
        else 0 with hm
      refine ⟨m, fun u hu s ne => ?_, fun s hs0 hs1 => ?_⟩
      · by_cases hs : arc s
        swap
        · exact absurd (dite_eq_right hs) ne
        have em : m u s = Δ ((x.1.val : ℤ) + k + τ s hs - e)
            ((x.1.val : ℤ) + k + τ s hs - e + c - k + u) := dite_eq_left hs
        rw [em] at ne ⊢
        have tb : τ s hs + k < b + c := (row s hs).choose_spec.2.1
        have te : min c e ≤ τ s hs := (row s hs).choose_spec.2.2.1
        have xc := x.2.2
        have row0 : (((p a₀ : ℤ) + 1 + ((x.1.val : ℤ) + k + τ s hs - e) : ℤ) : ZMod b) ≠ 0 := by
          have tres : (τ s hs : ZMod b) = s + e := (row s hs).choose_spec.1
          have eq : (((p a₀ : ℤ) + 1 + ((x.1.val : ℤ) + k + τ s hs - e) : ℤ) : ZMod b)
              = s + ((φ + x.1.val : ℕ) : ZMod b) + k := by
            have h0 := phase a₀
            push_cast at h0 ⊢
            rw [tres, ← h0]
            ring
          rw [eq]
          exact hs.1
        obtain ⟨a', I, J, q, hI, hJ, hZI⟩ := locate _ _ (by omega) (by omega)
          (Or.inl ⟨by omega, by omega, row0⟩) ne
        refine ⟨a', I, J, hZI, by omega, ?_⟩
        change ((I.val + φ : ℕ) : ZMod D) = _
        rw [hπv]
        have tres : (τ s hs : ZMod b) = s + e := (row s hs).choose_spec.1
        have e1 : ((I.val + φ : ℕ) : ZMod b)
            = s + k + ((φ + x.1.val : ℕ) : ZMod b) := by
          have e0 : ((I.val + φ : ℕ) : ℤ) = (x.1.val : ℤ) + k + τ s hs - e - q * b + φ := by
            push_cast
            omega
          have := congrArg (Int.cast : ℤ → ZMod b) e0
          push_cast at this ⊢
          rw [this, tres, ZMod.natCast_self]
          ring
        have := congrArg π e1
        rw [map_natCast, map_add, map_natCast] at this
        rw [this, (ZMod.natCast_eq_zero_iff _ _).2 dx, add_zero]
      · have hs : arc s := ⟨hs0, hs1⟩
        have H := (row s hs).choose_spec.2.2.2
        refine H.trans (sum_congr rfl fun u hu => ?_)
        have uk : u ≤ k := by have := mem_range.1 hu; omega
        have em : m u s = Δ ((x.1.val : ℤ) + k + τ s hs - e)
            ((x.1.val : ℤ) + k + τ s hs - e + c - k + u) := dite_eq_left hs
        have xc := x.2.2
        have xj : x.1.val + (k - u) < n := by
          have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hDb dx)
          omega
        have ez : z u = Δ ((x.1.val : ℤ) + k - u) ((x.1.val : ℤ) + c) := by
          have e1 : (x.1.val : ℤ) + k - u = ((x.1.val + (k - u) : ℕ) : ℤ) := by omega
          have e2 : (x.1.val : ℤ) + c = ((x.1.val + c : ℕ) : ℤ) := by omega
          rw [e1, e2, inwin _ _ xj xc]
          exact ite_eq_left uk
        rw [ez, em]
        rfl
    · have hx := hrange x
      have dx := corner x (Or.inr rfl)
      have hxc := x.2.2
      set x' := n - 1 - x.1.val - c with hx'
      have wle := (w a₀).le
      have wle' := (w' a₀).le
      have hsl := (h a₀).span_left
      have hsl' := (h' a₀).span_left
      have low := (S a₀).room
      have low' := (S a₀).room'
      have rotX : ∀ {m q : ℕ}, (m : ZMod b) = c → ((q + 1 : ℕ) : ZMod b) = φ → q + n + 1 ≤ m →
          ((m - (q + n + 1) + 1 + x' : ℕ) : ZMod b) = ((b - (φ + x.1.val) : ℕ) : ZMod b) := by
        intro m q hm hq le
        have e0 : m - (q + n + 1) + 1 + x' + (q + 1) + x.1.val + c = m := by omega
        have := congrArg (Nat.cast : ℕ → ZMod b) e0
        rw [Nat.cast_add _ c, Nat.cast_add _ x.1.val, Nat.cast_add _ (q + 1), hq, hm] at this
        rw [Nat.cast_sub hx.2.le, ZMod.natCast_self, Nat.cast_add φ]
        linear_combination this
      have lc' : (l' a₀ : ZMod b) = c := by
        obtain ⟨q, hq⟩ := (S a₀).cuts'.form
        rw [hq]
        push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add]
      obtain ⟨b1, b2, b3⟩ := bounds (b - (φ + x.1.val)) (by omega) (by omega)
        (Nat.dvd_sub hDb dx)
      have row : ∀ s, arc s → _ := fun s hs =>
        row_at (x := x') (k := k) (X := ((b - (φ + x.1.val) : ℕ) : ZMod b)) (s := s) hQ.neg (T a₀)
          c0 hcb heD hDb' (fun u hu v h1 h2 => by rw [blank u hu v h1 h2, neg_zero])
          (by omega) hkD (rotX lc (phase a₀) (by omega))
          (rotX lc' (phase' a₀) (by omega)) (X₀ := b - (φ + x.1.val)) rfl b1 b2 b3 hs.1 hs.2
      set τ : (s : ZMod b) → arc s → ℕ := fun s hs => (row s hs).choose with hτ
      set m : ℕ → ZMod b → HField := fun u s => if hs : arc s then
          Δ ((n : ℤ) - 1 - ((x' : ℤ) + k + τ s hs - e + c - k + u))
            ((n : ℤ) - 1 - ((x' : ℤ) + k + τ s hs - e))
        else 0 with hm
      -- the turned entries are entries of the straight domains
      have turn : ∀ i j : ℤ,
          ((h a₀).rot.board e (reach_rot (hreach a₀))).ent
              (((l a₀ - (p a₀ + n + 1) : ℕ) : ℤ) + 1 + i)
              (((l a₀ - (p a₀ + n + 1) : ℕ) : ℤ) + 1 + j)
            - ((h' a₀).rot.board e (reach_rot (hreach' a₀))).ent
              (((l' a₀ - (p' a₀ + n + 1) : ℕ) : ℤ) + 1 + i)
              (((l' a₀ - (p' a₀ + n + 1) : ℕ) : ℤ) + 1 + j)
          = Δ ((n : ℤ) - 1 - j) ((n : ℤ) - 1 - i) := by
        intro i j
        have a : ∀ {m q : ℕ} (i : ℤ), q + n + 1 ≤ m →
            (m : ℤ) - (((m - (q + n + 1) : ℕ) : ℤ) + 1 + i) = (q : ℤ) + 1 + ((n : ℤ) - 1 - i) :=
          fun i le => by omega
        rw [ent_board_rot, ent_board_rot]
        rw [a i (by have := (w a₀).le; have := (S a₀).room; omega),
          a j (by have := (w a₀).le; have := (S a₀).room; omega),
          a i (by have := (w' a₀).le; have := (S a₀).room'; omega),
          a j (by have := (w' a₀).le; have := (S a₀).room'; omega)]
      refine ⟨m, fun u hu s ne => ?_, fun s hs0 hs1 => ?_⟩
      · by_cases hs : arc s
        swap
        · exact absurd (dite_eq_right hs) ne
        have em : m u s = Δ ((n : ℤ) - 1 - ((x' : ℤ) + k + τ s hs - e + c - k + u))
            ((n : ℤ) - 1 - ((x' : ℤ) + k + τ s hs - e)) := dite_eq_left hs
        rw [em] at ne ⊢
        have tb : τ s hs + k < b + c := (row s hs).choose_spec.2.1
        have te : min c e ≤ τ s hs := (row s hs).choose_spec.2.2.1
        have xc := x.2.2
        have col0 : (((p a₀ : ℤ) + 1 + ((n : ℤ) - 1 - ((x' : ℤ) + k + τ s hs - e)) : ℤ)
            : ZMod b) ≠ c := by
          have tres : (τ s hs : ZMod b) = s + e := (row s hs).choose_spec.1
          have rot := rotX lc (phase a₀) (show p a₀ + n + 1 ≤ l a₀ by
            have := (S a₀).room
            omega)
          have le : p a₀ + n + 1 ≤ l a₀ := by
            have := (S a₀).room
            omega
          intro bad
          refine hs.1 ?_
          have eq : ((l a₀ - (p a₀ + n + 1) + 1 + x' : ℕ) : ZMod b) + s + e + k - e
              = (c : ZMod b) - (((p a₀ : ℤ) + 1 + ((n : ℤ) - 1 - ((x' : ℤ) + k + τ s hs - e)) : ℤ)
                : ZMod b) := by
            rw [Nat.cast_add _ x', Nat.cast_add _ 1, Nat.cast_sub le]
            push_cast
            rw [tres, lc]
            ring
          rw [bad, sub_self, rot] at eq
          change s + ((b - (φ + x.1.val) : ℕ) : ZMod b) + k = 0
          linear_combination eq
        obtain ⟨a', I, J, q, hI, hJ, hZI⟩ := locate _ _ (by omega) (by omega)
          (Or.inr ⟨by omega, by omega, col0⟩) ne
        refine ⟨a', I, J, hZI, by omega, ?_⟩
        change ((J.val + φ : ℕ) : ZMod D) + _ = (c : ZMod D)
        rw [hπv]
        have tres : (τ s hs : ZMod b) = s + e := (row s hs).choose_spec.1
        have e1 : ((J.val + φ : ℕ) : ZMod b) + (s + k)
            = c + ((φ + x.1.val : ℕ) : ZMod b) := by
          have e0 : ((J.val + φ : ℕ) : ℤ)
              = (x.1.val : ℤ) + c - k - τ s hs + e - q * b + φ := by
            push_cast
            omega
          have := congrArg (Int.cast : ℤ → ZMod b) e0
          push_cast at this ⊢
          rw [this, tres, ZMod.natCast_self]
          ring
        have := congrArg π e1
        rw [map_add, map_add π (c : ZMod b), map_natCast, map_natCast, map_natCast] at this
        rw [this, (ZMod.natCast_eq_zero_iff _ _).2 dx, add_zero]
      · have hs : arc s := ⟨hs0, hs1⟩
        have H := (row s hs).choose_spec.2.2.2
        refine (neg_eq_zero.2 H.symm).symm.trans
          ((sum_neg_distrib _).symm.trans (sum_congr rfl fun u hu => ?_))
        have uk : u ≤ k := by have := mem_range.1 hu; omega
        have em : m u s = Δ ((n : ℤ) - 1 - ((x' : ℤ) + k + τ s hs - e + c - k + u))
            ((n : ℤ) - 1 - ((x' : ℤ) + k + τ s hs - e)) := dite_eq_left hs
        have xc := x.2.2
        have jc : k - u ≤ x.1.val + c := by
          have := Nat.le_of_dvd (by omega) dx
          omega
        have ez : z u = Δ ((n : ℤ) - 1 - ((x' : ℤ) + c)) ((n : ℤ) - 1 - ((x' : ℤ) + k - u)) := by
          have ezu : z u = famResp (w a₀) (w' a₀) (Sum.inr x) (k - u) := ite_eq_left uk
          have e1 : (n : ℤ) - 1 - ((x' : ℤ) + c) = (x.1.val : ℤ) := by omega
          have e2 : (n : ℤ) - 1 - ((x' : ℤ) + k - u) = ((x.1.val + c - (k - u) : ℕ) : ℤ) := by
            omega
          rw [ezu, e1, e2, inwin _ _ (by omega) (by omega)]
          exact ite_eq_left jc
        have h1 := turn ((x' : ℤ) + k - u) ((x' : ℤ) + c)
        have h2 := turn ((x' : ℤ) + k + τ s hs - e) ((x' : ℤ) + k + τ s hs - e + c - k + u)
        rw [← ez] at h1
        rw [← em] at h2
        rw [h1, h2]
        change _ = z u * (Q u (s + (((b - (φ + x.1.val) : ℕ) : ZMod b) + k - u)) - Q u s)
          + m u s * (Q u (((b - (φ + x.1.val) : ℕ) : ZMod b) + c - e) + Q u s)
        ring
  obtain ⟨m, hm, hrow⟩ := main
  refine ⟨max 1 (c - e), z, m, by rw [hcD']; omega, fun u hu => ite_eq_left hu,
    fun u _ hu ne => absurd (ite_eq_right (not_le.2 hu)) ne, hm, fun s hsH hs => ?_⟩
  rw [hcD'] at hs ⊢
  have hs0 : s + (famCol b i : ZMod b) + k ≠ 0 := fun z => by
    refine hsH ?_
    have dX : D ∣ famCol b i := hi
    have XH : (famCol b i : ZMod b) ∈ H b D := by
      have := (mem_H (b := b) hDb (famCol b i : ℤ)).2 (by exact_mod_cast dX)
      rwa [Int.cast_natCast] at this
    have e : s + (k : ZMod b) = -(famCol b i : ZMod b) := by linear_combination z
    rw [e]
    exact neg_mem XH
  rw [hrow s hs0 hs, sum_add_distrib]
  congr 1
  unfold firstSum
  refine sum_subset (range_mono (show k + 1 ≤ b by omega)) fun u _ hu => ?_
  rw [mem_range] at hu
  have z0 : z u = 0 := ite_eq_right (by omega)
  rw [z0, zero_mul]

/-- **`lem:short-slab` for the family of slab comparisons** (`e ≤ c`): every member has equal
kernels and masks. -/
theorem short_slab_of_family [NeZero b] {Q : ℕ → ZMod b → HField}
    (hQ : SlabLists b d c e Q) (w : ∀ a, Window (h a).left (h a).span_left (p a) n)
    (w' : ∀ a, Window (h' a).left (h' a).span_left (p' a) n)
    (hU : ∀ a, CommonUnits (h a).left (h' a).left n)
    (c0 : 0 < c) (hcd : c < d) (hcb : c < b) (hed : e < d)
    (vis : ∀ a, CornersOnly (w a) (w' a) c d φ)
    (hrange : ∀ x : Corner n c d φ, 0 < φ + x.1.val ∧ φ + x.1.val < b)
    (hgrowth : SlabStep b d c e Q b)
    (S : ∀ D < b, SlabStep b d c e Q D →
      (∀ a, ∀ x y : Fin n, y.val = x.val + c → (wK (w a) - wK (w' a)) x y ≠ 0 → D ∣ φ + x.val) →
      (∀ a, SlabDomains (h a) (h' a) (hreach a) (hreach' a) b c D n (p a) (p' a) Q) ∧
      ∀ a, SlabDomains (h a).rot (h' a).rot (reach_rot (hreach a)) (reach_rot (hreach' a))
        b c D n (l a - (p a + n + 1)) (l' a - (p' a + n + 1)) fun u s => -Q u s)
    (blank : ∀ u < b, ∀ v : ℕ, u < v → v + c ≤ e → Q u (-(v : ZMod b)) = 0)
    (phase : ∀ a, ((p a + 1 : ℕ) : ZMod b) = φ) (phase' : ∀ a, ((p' a + 1 : ℕ) : ZMod b) = φ)
    (full : b ≤ φ + n) (start : φ ≤ c + 1)
    (outside : ∀ D < b, SlabStep b d c e Q D →
      (∀ a, ∀ x y : Fin n, y.val = x.val + c → (wK (w a) - wK (w' a)) x y ≠ 0 → D ∣ φ + x.val) →
      ∀ a₀, ∀ i j : ℤ, (c : ℤ) - D < j - i → j - i ≤ c → ¬(0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < n) →
      (min ((c : ℤ) - e) 0 ≤ i ∧ i < n + b ∧ (((p a₀ : ℤ) + 1 + i : ℤ) : ZMod b) ≠ 0) ∨
        (min ((c : ℤ) - e) 0 ≤ (n : ℤ) - 1 - j ∧ (n : ℤ) - 1 - j < n + b ∧ (((p a₀ : ℤ) + 1 + j
            : ℤ) : ZMod b)
            ≠ c) →
      ((h a₀).board e (hreach a₀)).ent ((p a₀ : ℤ) + 1 + i) ((p a₀ : ℤ) + 1 + j)
          - ((h' a₀).board e (hreach' a₀)).ent ((p' a₀ : ℤ) + 1 + i) ((p' a₀ : ℤ) + 1 + j) ≠ 0 →
      ∃ (a : α) (I J : Fin n) (q : ℤ), (I : ℤ) = i - q * b ∧ (J : ℤ) = j - q * b ∧
        ((h a₀).board e (hreach a₀)).ent ((p a₀ : ℤ) + 1 + i) ((p a₀ : ℤ) + 1 + j)
          - ((h' a₀).board e (hreach' a₀)).ent ((p' a₀ : ℤ) + 1 + i) ((p' a₀ : ℤ) + 1 + j)
          = (wK (w a) - wK (w' a)) I J)
    (a : α) : wK (w a) = wK (w' a) ∧ wS (w a) = wS (w' a) ∧ wP (w a) = wP (w' a) := by
  refine short_slab_family hQ w w' hU hcd vis hrange hgrowth (fun D D' hD _ conf a₀ => ?_) a
  obtain ⟨hdD, hDb⟩ := hD.dvd hQ.d_dvd
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hcD : c < D := lt_of_lt_of_le hcd
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hDb hb) hdD)
  rcases lt_or_eq_of_le (Nat.le_of_dvd hb hDb) with lt | rfl
  · obtain ⟨S1, S2⟩ := S D lt hD conf
    have heD : e < D := lt_of_lt_of_le hed (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hDb hb) hdD)
    exact subtracted_of_domains hQ w w' a₀ S1 S2 c0 hcb heD hcD hDb blank phase phase'
      hrange full start (outside D lt hD conf a₀)
  intro i hi
  refine absurd hi fun dv => ?_
  have inside : 0 < famCol D i ∧ famCol D i < D := by
    rcases i with x | x
    · exact hrange x
    · have := hrange x
      change 0 < D - (φ + x.1.val) ∧ D - (φ + x.1.val) < D
      omega
  have := Nat.le_of_dvd inside.1 dv
  omega

end SkewExistenceAyb.Slab.Three
