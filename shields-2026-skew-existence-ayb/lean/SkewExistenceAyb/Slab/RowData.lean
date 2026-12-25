/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.ShortSlab

/-!
# The coefficients of the positioned row

The part of the proof of `lem:short-slab` which identifies the surviving second coefficients with
`eq:corner-factor`: a nonzero window difference at adjusted length `t < D` factors through one
varying corner, and its two offsets are responses of that corner and of its turn, with residues
summing to `t`.  So `short_slab` needs only the subtracted form of `eq:ordered`
(`SubtractedRows`).
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Matrix

variable {N M n s s' b d c e φ D D' : ℕ} {A B : Diagram}
  {hA : IsConnectedSkew A} {hN : span A = N} {hB : IsConnectedSkew B} {hM : span B = M}

/-- The window difference at natural indices, zero outside the window. -/
noncomputable def diffAt (w : Window hA hN s n) (w' : Window hB hM s' n) (i j : ℕ) : HField :=
  if h : i < n ∧ j < n then (wK w - wK w') ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

lemma diffAt_val (w : Window hA hN s n) (w' : Window hB hM s' n) (i j : Fin n) :
    diffAt w w' i j = (wK w - wK w') i j := by
  rw [diffAt, dite_eq_left ⟨i.isLt, j.isLt⟩]

/-- The column of a family member: the corner `x` itself, or its turn. -/
def famCol (b : ℕ) : Corner n c d φ ⊕ Corner n c d φ → ℕ :=
  Sum.elim (fun x => φ + x.1.val) fun x => b - (φ + x.1.val)

/-- The responses of a family member: `(x + j, x + c)` at a corner, `(x, x + c - j)` at its
turn. -/
noncomputable def famResp (w : Window hA hN s n) (w' : Window hB hM s' n) :
    Corner n c d φ ⊕ Corner n c d φ → ℕ → HField :=
  Sum.elim (fun x j => diffAt w w' (x.1.val + j) (x.1.val + c)) fun x j =>
    if j ≤ x.1.val + c then diffAt w w' x.1.val (x.1.val + c - j) else 0

/-- Position of a second coefficient `(I, J)` relative to the start `s + k`. -/
def Placed (φ c D : ℕ) (t : ZMod D) : Corner n c d φ ⊕ Corner n c d φ → ℕ → ℕ → Prop :=
  fun i I J => Sum.elim (fun _ => ((I + φ : ℕ) : ZMod D) = t)
    (fun _ => ((J + φ : ℕ) : ZMod D) + t = c) i

/-- **The subtracted form of `eq:ordered`** at a step `D → D'`: `eq:positioned-row` with first
coefficients the corner responses and second coefficients window differences `(I, J)` of adjusted
length `k - u`. -/
def SubtractedRows [NeZero b] (e D' : ℕ) (Q : ℕ → ZMod b → HField) (w : Window hA hN s n)
    (w' : Window hB hM s' n) (d c φ D : ℕ) : Prop :=
  ∀ i : Corner n c d φ ⊕ Corner n c d φ, D ∣ famCol b i → ∀ k, 0 < k → k < D →
    ∃ (μ : ℕ) (z : ℕ → HField) (m : ℕ → ZMod b → HField),
      ((c % D : ℕ) : ℤ) - e ≤ μ ∧
      (∀ u ≤ k, z u = famResp w w' i (k - u)) ∧
      (∀ u < b, k < u → z u ≠ 0 → (D' : ℤ) ∣ (famCol b i : ℤ) + k - u) ∧
      (∀ u ≤ k, ∀ s : ZMod b, m u s ≠ 0 → ∃ I J : Fin n, m u s = (wK w - wK w') I J ∧
        J.val + (k - u) = I.val + c ∧
        Placed φ c D (((s + (k : ZMod b)).val : ℕ) : ZMod D) i I J) ∧
      (∀ s : ZMod b, s + (k : ZMod b) ∉ H b D →
        (∀ j, j + μ ≤ k → s ≠ ((((c % D : ℕ) : ℤ) - e - k + j : ℤ) : ZMod b)) →
        0 = firstSum Q z (fun u => (famCol b i : ZMod b) + k - u) s
          + ∑ u ∈ Finset.range (k + 1),
              m u s * (Q u ((famCol b i : ZMod b) + ((c % D : ℕ) : ZMod b) - e) + Q u s))

/-- **The two offsets of a surviving second coefficient.**  A nonzero difference at adjusted
length `t < D` factors through a corner `z` on `D`; the offsets `I - z` and `z + c - J` add to
`t`, and each positive one is a nonzero response. -/
theorem offsets_of_ne (w : Window hA hN s n) (w' : Window hB hM s' n) (hU : CommonUnits hA hB n)
    (vis : CornersOnly w w' c d φ) (hdD : d ∣ D)
    (conf : ∀ x y : Fin n, y.val = x.val + c → (wK w - wK w') x y ≠ 0 → D ∣ φ + x.val)
    {I J : Fin n} {t : ℕ} (ht : J.val + t = I.val + c) (htD : t < D)
    (hne : (wK w - wK w') I J ≠ 0) :
    ∃ z : Corner n c d φ, D ∣ φ + z.1.val ∧ z.1.val ≤ I.val ∧ J.val ≤ z.1.val + c ∧
      (0 < I.val - z.1.val → famResp w w' (Sum.inl z) (I.val - z.1.val) ≠ 0) ∧
      (0 < z.1.val + c - J.val → famResp w w' (Sum.inr z) (z.1.val + c - J.val) ≠ 0) := by
  have visD : CornersOnly w w' c D φ := fun x y hxy h =>
    ⟨(vis x y hxy h).1, conf x y (vis x y hxy h).1 h⟩
  obtain ⟨x, y, hy, hD, hj, hi, -, -, h1, h2, -⟩ :=
    (slab_corner w w' hU visD hne).2 (by omega) (by omega)
  refine ⟨⟨x, hdD.trans hD, hy ▸ y.isLt⟩, hD, hi, hj, fun _ => ?_, fun _ => ?_⟩
  · have e1 : x.val + (I.val - x.val) = I.val := by omega
    change diffAt w w' (x.val + (I.val - x.val)) (x.val + c) ≠ 0
    rw [e1, ← hy, diffAt_val]
    exact h1
  · have e1 : x.val + c - (x.val + c - J.val) = J.val := by omega
    change (if x.val + c - J.val ≤ x.val + c then
      diffAt w w' x.val (x.val + c - (x.val + c - J.val)) else 0) ≠ 0
    rw [ite_eq_left (Nat.sub_le _ _), e1, diffAt_val]
    exact h2

lemma famResp_zero (w : Window hA hN s n) (w' : Window hB hM s' n) (x : Corner n c d φ) :
    famResp w w' (Sum.inr x) 0 = famResp w w' (Sum.inl x) 0 := by
  change (if 0 ≤ x.1.val + c then diffAt w w' x.1.val (x.1.val + c - 0) else 0)
    = diffAt w w' (x.1.val + 0) (x.1.val + c)
  rw [ite_eq_left (Nat.zero_le _), Nat.sub_zero, Nat.add_zero]

/-- **`lem:short-slab`, from the subtracted form of `eq:ordered`.**  At each step, knowing that
the varying corners lie on it, it suffices to give the subtracted identity. -/
theorem short_slab_of_rows [NeZero b] {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q)
    (w : Window hA hN s n) (w' : Window hB hM s' n) (hU : CommonUnits hA hB n) (hcd : c < d)
    (vis : CornersOnly w w' c d φ)
    (hrange : ∀ x : Corner n c d φ, 0 < φ + x.1.val ∧ φ + x.1.val < b)
    (hreach : SlabStep b d c e Q b)
    (hS : ∀ D D', SlabStep b d c e Q D → IsSucc c e Q D D' →
      (∀ x y : Fin n, y.val = x.val + c → (wK w - wK w') x y ≠ 0 → D ∣ φ + x.val) →
      SubtractedRows e D' Q w w' d c φ D) :
    wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w' := by
  set X : Corner n c d φ ⊕ Corner n c d φ → ℕ := famCol b with hX
  set R : Corner n c d φ ⊕ Corner n c d φ → ℕ → HField := famResp w w' with hR
  have hX0 : ∀ i, 0 < X i ∧ X i < b := by
    rintro (x | x)
    · exact hrange x
    · have := hrange x
      change 0 < b - (φ + x.1.val) ∧ b - (φ + x.1.val) < b
      omega
  have hXd : ∀ i, d ∣ X i := by
    rintro (x | x)
    · exact x.2.1
    · exact Nat.dvd_sub hQ.d_dvd x.2.1
  have zero : ∀ i, R i 0 = 0 := by
    refine positioned_row_corners (x := X) (resp := R) hQ (fun i => (hX0 i).1)
      (fun i => (hX0 i).2) hXd hreach fun D D' hD hs ih => ?_
    obtain ⟨hdD, hDb⟩ := hD.dvd hQ.d_dvd
    have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hDb hQ.b_pos
    have hcD : c < D := lt_of_lt_of_le hcd (Nat.le_of_dvd hDpos hdD)
    have hmod : c % D = c := Nat.mod_eq_of_lt hcD
    -- the varying corners lie on `D`
    have conf : ∀ x y : Fin n, y.val = x.val + c → (wK w - wK w') x y ≠ 0 → D ∣ φ + x.val := by
      intro x y hy hne
      have hxd : d ∣ φ + x.val := (vis x y (by rw [Fin.le_def]; omega) hne).2
      have hxc : x.val + c < n := hy ▸ y.isLt
      refine ih (Sum.inl ⟨x, hxd, hxc⟩) ?_
      change diffAt w w' (x.val + 0) (x.val + c) ≠ 0
      rw [Nat.add_zero, ← hy, diffAt_val]
      exact hne
    have hSD := hS D D' hD hs conf
    refine ⟨fun i => i.2, fun i => ?_, fun i k hk0 hkD => ?_⟩
    · have h := hX0 i.1
      intro h0
      rw [hmod] at h0
      have h1 : (((X i.1 : ℕ)) : ZMod b) = 0 := by
        have : ((c : ℤ) - (c : ℕ) - (X i.1 : ℕ)) = -((X i.1 : ℕ) : ℤ) := by omega
        rw [this, Int.cast_neg, neg_eq_zero, Int.cast_natCast] at h0
        exact h0
      rw [ZMod.natCast_eq_zero_iff] at h1
      have := Nat.le_of_dvd h.1 h1
      omega
    obtain ⟨μ, z, m, hμ, hz, hzhi, hm, heq⟩ := hSD i.1 i.2 k hk0 hkD
    refine ⟨μ, z, m, hμ, hz, hzhi, fun u hu s hmu => ?_, heq⟩
    obtain ⟨I, J, hmIJ, ht, hpl⟩ := hm u hu s hmu
    obtain ⟨y, hDy, hyI, hJy, hα, hβ⟩ := offsets_of_ne w w' hU vis hdD conf ht (by omega)
      (hmIJ ▸ hmu)
    set α := I.val - y.1.val with hαdef
    set β := y.1.val + c - J.val with hβdef
    have hsum : α + β = k - u := by omega
    have hzD : (((y.1.val + φ : ℕ)) : ZMod D) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, Nat.add_comm]
      exact hDy
    -- residues modulo `D`
    set π : ZMod b →+* ZMod D := ZMod.castHom hDb (ZMod D) with hπ
    have hπv : ∀ v : ZMod b, ((v.val : ℕ) : ZMod D) = π v := fun v => by
      rw [hπ, ZMod.castHom_apply, ZMod.natCast_val]
    have res : ∀ (v : ZMod b) (a : ℕ), a < D → π v = (a : ZMod D) → v.val % D = a := by
      intro v a ha h
      rw [← hπv, CharP.natCast_eq_natCast (ZMod D) D] at h
      exact Eq.trans h (Nat.mod_eq_of_lt ha)
    have second : (-s - (u : ZMod b)) = ((k - u : ℕ) : ZMod b) - (s + (k : ZMod b)) := by
      rw [Nat.cast_sub hu]
      ring
    have hfam : ∀ i' : Corner n c d φ ⊕ Corner n c d φ, (∃ x, (i' = Sum.inl x ∨ i' = Sum.inr x) ∧
        x = y) → D ∣ X i' := by
      rintro i' ⟨x, hx | hx, rfl⟩
      · rw [hx]; exact hDy
      · rw [hx]; exact Nat.dvd_sub hDb hDy
    -- which offset is the residue of `s + k` depends on the orientation
    have main : ((s + (k : ZMod b)).val % D = α ∧ (-s - (u : ZMod b)).val % D = β) ∨
        ((s + (k : ZMod b)).val % D = β ∧ (-s - (u : ZMod b)).val % D = α) := by
      have finish : ∀ a a' : ℕ, a + a' = k - u → π (s + (k : ZMod b)) = (a : ZMod D) →
          (s + (k : ZMod b)).val % D = a ∧ (-s - (u : ZMod b)).val % D = a' := by
        intro a a' haa h
        refine ⟨res _ a (by omega) h, res _ a' (by omega) ?_⟩
        rw [second, map_sub, map_natCast, h, ← haa]
        push_cast
        ring
      rcases i with ⟨x | x, hi⟩
      · change ((I.val + φ : ℕ) : ZMod D) = _ at hpl
        rw [hπv] at hpl
        refine Or.inl (finish α β hsum ?_)
        have e1 : I.val + φ = α + (y.1.val + φ) := by omega
        rw [← hpl, e1, Nat.cast_add, hzD, add_zero]
      · change ((J.val + φ : ℕ) : ZMod D) + _ = (c : ZMod D) at hpl
        rw [hπv] at hpl
        have h := finish β α (by omega) ?_
        · exact Or.inr h
        have e1 : β + (J.val + φ) = c + (y.1.val + φ) := by omega
        have e2 := congrArg (Nat.cast : ℕ → ZMod D) e1
        rw [Nat.cast_add, Nat.cast_add c, hzD, add_zero] at e2
        linear_combination hpl - e2
    have wit : ∀ a : ℕ, 0 < a → a = α ∨ a = β → ∃ i' : {i // D ∣ X i}, R i'.1 a ≠ 0 := by
      rintro a ha (rfl | rfl)
      · exact ⟨⟨Sum.inl y, hfam _ ⟨y, Or.inl rfl, rfl⟩⟩, hα ha⟩
      · exact ⟨⟨Sum.inr y, hfam _ ⟨y, Or.inr rfl, rfl⟩⟩, hβ ha⟩
    rcases main with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact ⟨hsum, fun h => wit _ h (Or.inl rfl), fun h => wit _ h (Or.inr rfl)⟩
    · rw [h1, h2]
      exact ⟨by omega, fun h => wit _ h (Or.inr rfl), fun h => wit _ h (Or.inl rfl)⟩
  have h : wK w = wK w' := by
    refine wK_eq_of_corners w w' hU vis fun x y hy hx => ?_
    have hxc : x.val + c < n := hy ▸ y.isLt
    have h := zero (Sum.inl ⟨x, hx, hxc⟩)
    change diffAt w w' (x.val + 0) (x.val + c) = 0 at h
    rwa [Nat.add_zero, ← hy, diffAt_val, Matrix.sub_apply, sub_eq_zero] at h
  exact ⟨h, masks_eq_of_wK_eq w w' hU h⟩

end SkewExistenceAyb.Slab
