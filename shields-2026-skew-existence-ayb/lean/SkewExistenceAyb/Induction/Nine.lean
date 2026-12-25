/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.CoprimeAssembly

/-!
# `subsec:relocation`: the exception at span nine

The mixed word of pitch two is forced, its outer of span four is `10100`, `11010` in one of the two
readings, and no other closed word with the same label counts has the same skew Schur function.

**Differs from the paper's route.**  The mate of the outer is excluded by evaluating the two
Jacobi--Trudi determinants, not through `E_{<N}`.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset Matrix

/-- The values at which the complete functions are evaluated. -/
private def hv (d : ℤ) : ℤ :=
  if d < 0 then 0 else if d = 0 then 1 else if d = 1 then 2 else if d = 2 then 7
  else if d = 3 then 19 else 53

private def ys (u : Fin 5 → Bool) : List ℕ := ((List.finRange 5).filter u).map Fin.val

private def xs (v : Fin 5 → Bool) : List ℕ :=
  ((List.finRange 5).filter fun j => !v j).map Fin.val

/-- The Jacobi--Trudi determinant of the closed word with supports `u`, `v`, evaluated. -/
private def val (u v : Fin 5 → Bool) : ℤ :=
  if h : (xs v).length = (ys u).length then
    (Matrix.of fun i j : Fin (ys u).length =>
      hv (((xs v).get (i.cast h.symm) : ℤ) - ((ys u).get j : ℤ))).det
  else 0

private def height (u v : Fin 5 → Bool) (j : Fin 5) : ℤ :=
  ∑ i ∈ Finset.Iic j, ((if u i then (1 : ℤ) else 0) + (if v i then 1 else 0) - 1)

private def count (u : Fin 5 → Bool) : ℕ := (ys u).length

private def refU : Fin 5 → Bool := ![true, false, true, false, false]
private def refV : Fin 5 → Bool := ![true, true, false, true, false]

private theorem separate (u0 v0 : Fin 5 → Bool)
    (h0 : (u0 = refU ∧ v0 = refV) ∨ (u0 = refV ∧ v0 = refU)) :
    ∀ u v : Fin 5 → Bool, u 0 = true → v 0 = true → u 4 = false → v 4 = false →
      count u = count u0 → count v = count v0 → (∀ j : Fin 5, j ≠ 4 → 0 < height u v j) →
      (u = u0 ∧ v = v0) ∨ val u v ≠ val u0 v0 := by
  rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

private theorem eval_hh (d : ℤ) :
    MvPolynomial.eval (fun i : ℕ+ => (hv i : ℚ)) (hh d) = (hv d : ℚ) := by
  unfold hh
  split
  · next h => simp [hv, h]
  · next h =>
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hv, hPos]
    · have : hPos n = MvPolynomial.X ⟨n, hn⟩ := by
        unfold hPos
        rw [dite_eq_left hn]
      rw [Int.toNat_natCast, this]
      exact MvPolynomial.eval_X _

/-- The evaluated function of a connected diagram of span four is `val` of its supports. -/
private theorem eval_cellSchur {A : Diagram} (hA : IsConnectedSkew A) (hs : span A = 4)
    (u v : Fin 5 → Bool)
    (hu : ∀ j : Fin 5, u j = true ↔
      SkewRestorationClock.Words.support (wordX A) (wordY A) .Y j = 1)
    (hv' : ∀ j : Fin 5, v j = true ↔
      SkewRestorationClock.Words.support (wordX A) (wordY A) .X j = 1) :
    MvPolynomial.eval (fun i : ℕ+ => (hv i : ℚ)) (cellSchur A) = (val u v : ℚ) := by
  have cw := closedWord_wordX_wordY hA
  have binX : ∀ j : Fin 5, wordX A j = 0 ∨ wordX A j = 1 := fun j =>
    (cw.binary_le (by have := j.isLt; omega)).1
  have iy : ∀ k, k ∈ (ys u).toFinset ↔ k ∈ boundaryY A := by
    intro k
    simp only [ys, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      boundaryY, mem_filter, mem_range, hs]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.isLt, (hu j).mp hj⟩
    · rintro ⟨hk, h⟩
      exact ⟨⟨k, hk⟩, (hu ⟨k, hk⟩).mpr h, rfl⟩
  have ix : ∀ k, k ∈ (xs v).toFinset ↔ k ∈ boundaryX A := by
    intro k
    simp only [xs, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      boundaryX, mem_filter, mem_range, hs, Bool.not_eq_true']
    have key : ∀ j : Fin 5, v j = false ↔ wordX A j = 1 := by
      intro j
      have h1 := hv' j
      change v j = true ↔ 1 - wordX A j = 1 at h1
      have h2 := binX j
      cases hvj : v j <;> rw [hvj] at h1 <;> simp at h1 ⊢ <;> omega
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.isLt, (key j).mp hj⟩
    · rintro ⟨hk, h⟩
      exact ⟨⟨k, hk⟩, (key ⟨k, hk⟩).mpr h, rfl⟩
  have sorted : ∀ (w : Fin 5 → Bool),
      (((List.finRange 5).filter w).map Fin.val).Pairwise (· < ·) := by
    intro w
    refine List.Pairwise.map _ (fun a b (h : a < b) => h) ?_
    exact List.Pairwise.filter _ (List.pairwise_lt_finRange 5)
  have sy : (ys u).Pairwise (· < ·) := sorted u
  have sx : (xs v).Pairwise (· < ·) := sorted fun j => !v j
  have len : (xs v).length = (ys u).length := by
    obtain ⟨S⟩ := nonempty_seats hA
    have cX : (boundaryX A).card = S.rows + 1 := by
      rw [← S.image_x, card_image_of_injective _ S.x_mono.injective, card_univ, Fintype.card_fin]
    have cY : (boundaryY A).card = S.rows + 1 := by
      rw [← S.image_y, card_image_of_injective _ S.y_mono.injective, card_univ, Fintype.card_fin]
    have lx : (xs v).toFinset.card = (xs v).length :=
      List.toFinset_card_of_nodup sx.nodup
    have ly : (ys u).toFinset.card = (ys u).length :=
      List.toFinset_card_of_nodup sy.nodup
    rw [← lx, ← ly, Finset.ext ix, Finset.ext iy, cX, cY]
  set x : Fin (ys u).length → ℕ := fun i => (xs v).get (i.cast len.symm) with hx
  set y : Fin (ys u).length → ℕ := fun j => (ys u).get j with hy
  have mx : StrictMono x := fun a b h => by
    exact List.pairwise_iff_get.mp sx _ _ h
  have my : StrictMono y := fun a b h => List.pairwise_iff_get.mp sy _ _ h
  have imx : Finset.univ.image x = boundaryX A := by
    ext k
    rw [← ix, mem_image, List.mem_toFinset, List.mem_iff_get]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.cast len, mem_univ _, by rw [hx]; simp⟩
  have imy : Finset.univ.image y = boundaryY A := by
    ext k
    rw [← iy, mem_image, List.mem_toFinset, List.mem_iff_get]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, mem_univ _, rfl⟩
  rw [cellSchur_eq_jtDet_of_image hA mx my imx imy, jtDet, val, dite_eq_left len,
    RingHom.map_det, Int.cast_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eval_hh, hx, hy]

/-- **The exception at span nine** (`NineStatement`), given the common outer. -/
theorem nine_of (hMC : MixedCommonOuterStatement) : NineStatement := by
  intro E C hE hC hsE hsC hoE hoC hord m hmix x y h1 h2 hd
  obtain ⟨v1, v2, d⟩ := exists_pitchData hE hoE hord
  have hco : Nat.Coprime 3 2 := by decide
  set l := m.swap with hl
  have lm : l ≠ m := by rw [hl]; cases m <;> simp [Label.swap]
  have nv : ∀ r', (l, r') ∉ diagramVariesSet C 2 := by
    intro r' h
    obtain ⟨a, b, hab⟩ := hmix
    rw [hab, mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact lm h
  -- the variable slots of `E`
  obtain ⟨a, b, hab⟩ := hord
  have varies : ∀ v, v = v1 ∨ v = v2 → v ∈ diagramVariesSet E 3 := by
    intro v hv
    have vs : v.2 < 3 := by
      rcases hv with h | h <;> rw [h]
      exacts [d.lt1, d.lt2]
    obtain ⟨i1, a1, -, -, -, m1, -, u1, -⟩ := d.two v hv 1 (Or.inr rfl)
    obtain ⟨i0, a0, -, -, -, m0, -, u0, -⟩ := d.two v hv 0 (Or.inl rfl)
    refine mem_variesSet.mpr ⟨vs, ?_⟩
    by_contra hc
    have const := not_varies_iff.mp hc i1 i0 a1 a0 m1 m0
    have e : SkewRestorationClock.Words.support (wordX E) (wordY E) v.1 i1
        = SkewRestorationClock.Words.support (wordX E) (wordY E) v.1 i0 := by
      cases hv1 : v.1 <;> rw [hv1] at const <;> simp only [word] at const <;>
        simp only [SkewRestorationClock.Words.support, const]
    exact one_ne_zero (u1.symm.trans (e.trans u0))
  have v12 : ({v1, v2} : Finset (Label × ℕ)) = diagramVariesSet E 3 := by
    refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · rw [mem_insert, mem_singleton] at hv
      exact varies v hv
    · rw [card_pair d.ne, hab]; exact card_le_two
  have slot : ∀ k : Label, ∃ r, (k, r) ∈ diagramVariesSet E 3 ∧
      ∀ r', (k, r') ∈ diagramVariesSet E 3 → r' = r := by
    intro k
    cases k
    · exact ⟨a, by rw [hab]; simp, fun r' h => by rw [hab] at h; simpa using h⟩
    · exact ⟨b, by rw [hab]; simp, fun r' h => by rw [hab] at h; simpa using h⟩
  have inv : ∀ (k : Label) (r : ℕ), (k, r) ∈ diagramVariesSet E 3 →
      (k, r) = v1 ∨ (k, r) = v2 := by
    intro k r h
    rwa [← v12, mem_insert, mem_singleton] at h
  have vless : ∀ (k : Label) (r : ℕ), (∀ r', (k, r') ∈ diagramVariesSet E 3 → r' = r) →
      ∀ v, v = v1 ∨ v = v2 → v.1 = k → v = (k, r) := by
    intro k r uniq v hv hvk
    have m' := varies v hv
    have e : v = (k, v.2) := Prod.ext hvk rfl
    rw [e] at m' ⊢
    rw [uniq _ m']
  have err : ∀ (k : Label), ∀ i ≤ 9,
      SkewRestorationClock.Words.support (wordX E) (wordY E) k i
        ≠ SkewRestorationClock.Words.support (wordX C) (wordY C) k i →
      (k, i) = x ∨ (k, i) = y := by
    intro k i hi hne
    have a' := support_binary (closedWord_wordX_wordY hE) k (show i ≤ span E by omega)
    have b' := support_binary (closedWord_wordX_wordY hC) k (show i ≤ span C by omega)
    rcases a' with a' | a'
    · exact Or.inr (mem_singleton.mp (h2 ▸ mem_losses.mpr ⟨by omega, by omega, a'⟩))
    · exact Or.inl (mem_singleton.mp (h1 ▸ mem_losses.mpr ⟨by omega, a', by omega⟩))
  -- both disagreements lie on the fixed label of `C`
  have both : x.1 = l ∧ y.1 = l := by
    by_contra both
    obtain ⟨r, rm, ru⟩ := slot l
    obtain ⟨z, hz⟩ : ∃ z, ∀ i ≤ span E,
        SkewRestorationClock.Words.support (wordX E) (wordY E) l i
          ≠ SkewRestorationClock.Words.support (wordX C) (wordY C) l i → i = z := by
      by_cases hx : x.1 = l
      · refine ⟨x.2, fun i hi hne => ?_⟩
        rcases err l i (by omega) hne with h | h
        · exact congrArg Prod.snd h
        · exact absurd ⟨hx, (congrArg Prod.fst h).symm⟩ both
      · refine ⟨y.2, fun i hi hne => ?_⟩
        rcases err l i (by omega) hne with h | h
        · exact absurd (congrArg Prod.fst h).symm hx
        · exact congrArg Prod.snd h
    exact not_coprime_of_ordinary_mixed hE hC (hsC.trans hsE.symm) le_rfl le_rfl d
      (by omega) (vless l r ru) (inv l r rm) nv hz hco
  have same : ∀ i ≤ 9, SkewRestorationClock.Words.support (wordX E) (wordY E) m i
      = SkewRestorationClock.Words.support (wordX C) (wordY C) m i := by
    intro i hi
    by_contra hne
    rcases err m i hi hne with h | h
    · exact lm (both.1.symm.trans (congrArg Prod.fst h).symm)
    · exact lm (both.2.symm.trans (congrArg Prod.fst h).symm)
  -- on the other label `E` is constant on the residues one and two
  obtain ⟨r, rm, ru⟩ := slot m
  have r0 : r = 0 := by
    have full : r + 3 * 3 ≤ span E := d.full (v := (m, r)) (inv m r rm)
    omega
  have constE : ∀ i ≤ 9, ∀ j ≤ 9, i % 3 = j % 3 → i % 3 ≠ 0 →
      SkewRestorationClock.Words.support (wordX C) (wordY C) m i
        = SkewRestorationClock.Words.support (wordX C) (wordY C) m j := by
    intro i hi j hj hij h0
    rw [← same i hi, ← same j hj]
    have nm : (m, i % 3) ∉ diagramVariesSet E 3 := fun h => h0 ((ru _ h).trans r0)
    refine d.const m i (by omega) j (by omega) hij (fun e => ?_) (fun e => ?_)
    · exact nm (e ▸ varies v1 (Or.inl rfl))
    · exact nm (e ▸ varies v2 (Or.inr rfl))
  -- the mate of `C` and the common outer
  obtain ⟨-, -, D, hD, hn, ht, -⟩ := hoC
  have hsD : span D = 9 := (coequal_invariants hC hD hn.coequal).1.symm.trans hsC
  obtain ⟨χ, χ', hχ, hχ', hch, hch', hper, hω, houter⟩ :=
    hMC C D 2 hn le_rfl (by omega) ht (by
      obtain ⟨a', b', h'⟩ := hmix
      exact ⟨m, a', b', h'⟩)
  have hVC := ht.card_variesSet_le
  have hVD := ht.symm.card_variesSet_le
  obtain ⟨⟨cC, vC, -, -⟩, -⟩ := two_positions hC (b := 2) (M := 4) (w := 1) le_rfl (by omega)
    one_lt_two hsC hVC
  obtain ⟨hspanF, -, -, hwidlt⟩ := chart_numbers hχ hch hper
  have hwid : χ.ω.width = 1 := by omega
  have hM4 : span χ.D = 4 := by omega
  obtain ⟨s, t, hph, hsw, htw, hVs, hports⟩ :=
    chart_phases (M := 4) (w := 1) hC hχ hch hper hwid le_rfl (by omega) one_lt_two hsC hVC
  have hper' : χ'.period = (2 : ℕ) := by
    rw [← hper]; exact congrArg MarkedInner.period hω
  have hM4' : span χ'.D = 4 := by
    obtain ⟨h', -, -, -⟩ := chart_numbers hχ' hch' hper'
    rw [hω, hsD] at h'
    omega
  have portsD : ∀ j ≤ 4, PortEquations χ.ω.case (wordX D) (wordY D) 2 s t j
      (wordX χ'.D j) (wordY χ'.D j) := by
    intro j hj
    have hD' := hχ'.1
    obtain ⟨z, hz⟩ := hch'
    have hz' : D = translate z (χ.ω.compose χ'.D) := by rw [hz, Chart.parent, hω]
    have hC'' : IsConnectedSkew (χ.ω.compose χ'.D) := hχ.2.2.2.isConnectedSkew_compose hD'
    have hspanC : span (χ.ω.compose χ'.D) = 9 := by rw [← hsD, hz', span_translate]
    have p1 := compose_ports_words hχ.2.2.2 hper hph hD' (j := j) (by omega)
    have hsN : j * 2 + s ≤ span (χ.ω.compose χ'.D) := by omega
    have htN : j * 2 + t ≤ span (χ.ω.compose χ'.D) := by omega
    have e1 : wordX D (j * 2 + s) = wordX (χ.ω.compose χ'.D) (j * 2 + s) := by
      rw [hz']; exact wordX_translate hC'' z hsN
    have e2 : wordX D (j * 2 + t) = wordX (χ.ω.compose χ'.D) (j * 2 + t) := by
      rw [hz']; exact wordX_translate hC'' z htN
    have e3 : wordY D (j * 2 + s) = wordY (χ.ω.compose χ'.D) (j * 2 + s) := by
      rw [hz']; exact wordY_translate hC'' z hsN
    have e4 : wordY D (j * 2 + t) = wordY (χ.ω.compose χ'.D) (j * 2 + t) := by
      rw [hz']; exact wordY_translate hC'' z htN
    unfold PortEquations at p1 ⊢
    cases hcase : χ.ω.case <;> simp only [hcase] at p1 ⊢ <;> simp only [e1, e2, e3, e4] <;>
      exact p1
  -- the slot reading the outer `Y` is at phase `t`, the one reading `X` at phase `s`
  have mixed : (χ.ω.case = .c ∧ m = .X) ∨ (χ.ω.case = .d ∧ m = .Y) := by
    obtain ⟨a', b', hab'⟩ := hmix
    have two : (portSlots χ.ω.case s t).card = 2 := by rw [← hVs]; exact cC
    have m1 : (m, a') ∈ portSlots χ.ω.case s t := by rw [← hVs, hab']; simp
    have m2 : (m, b') ∈ portSlots χ.ω.case s t := by rw [← hVs, hab']; simp
    have ne : a' ≠ b' := by
      intro e
      rw [hab', e, pair_eq_singleton, card_singleton] at cC
      omega
    cases hcase : χ.ω.case <;> rw [hcase] at m1 m2
    · exfalso
      cases m <;> simp [portSlots] at m1 m2 <;> omega
    · exfalso
      cases m <;> simp [portSlots] at m1 m2 <;> omega
    · cases m
      · exact Or.inl ⟨rfl, rfl⟩
      · simp [portSlots] at m1
    · cases m
      · simp [portSlots] at m1
      · exact Or.inr ⟨rfl, rfl⟩
  have read : ∀ (F Z : Diagram), (∀ j ≤ 4, PortEquations χ.ω.case (wordX F) (wordY F) 2 s t j
        (wordX Z j) (wordY Z j)) → ∀ j ≤ 4,
      SkewRestorationClock.Words.support (wordX F) (wordY F) m (j * 2 + t)
          = SkewRestorationClock.Words.support (wordX Z) (wordY Z) .Y j ∧
        SkewRestorationClock.Words.support (wordX F) (wordY F) m (j * 2 + s)
          = SkewRestorationClock.Words.support (wordX Z) (wordY Z) .X j := by
    intro F Z h j hj
    have p := h j hj
    rcases mixed with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> rw [hc] at p <;>
      simp only [PortEquations] at p <;> obtain ⟨p1, p2⟩ := p <;>
      simp only [SkewRestorationClock.Words.support] <;> constructor <;> omega
  have st : (t = 0 ∧ s = 1) ∨ (t = 1 ∧ s = 0) := by
    have ne : s ≠ t := by
      intro e
      have : (portSlots χ.ω.case s t).card = 2 := by rw [← hVs]; exact cC
      rcases mixed with ⟨hc, -⟩ | ⟨hc, -⟩ <;> rw [hc, e] at this <;> simp [portSlots] at this
    omega
  have inS : ∀ r' ≤ 1, (m, r') ∈ diagramVariesSet C 2 := by
    intro r' hr'
    rw [hVs]
    rcases mixed with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> rw [hc] <;> simp [portSlots] <;> omega
  have ends : ∀ r' ≤ 1, SkewRestorationClock.Words.support (wordX C) (wordY C) m r' = 1 ∧
      SkewRestorationClock.Words.support (wordX C) (wordY C) m (4 * 2 + r') = 0 := by
    intro r' hr'
    have h := vC (m, r') (inS r' hr')
    exact ⟨h.2.1, h.2.2⟩
  have c0 := (ends 0 (by omega)).1
  have c1 := (ends 1 le_rfl).1
  have c8 := (ends 0 (by omega)).2
  have c9 := (ends 1 le_rfl).2
  have c4 := constE 4 (by omega) 1 (by omega) rfl (by omega)
  have c7 := constE 7 (by omega) 1 (by omega) rfl (by omega)
  have c2 := constE 2 (by omega) 8 (by omega) rfl (by omega)
  have c5 := constE 5 (by omega) 8 (by omega) rfl (by omega)
  -- the heights of the outer of `C`
  have cwZ := closedWord_wordX_wordY hχ.1
  have heights : ∀ (Z : Diagram), ∀ j, wordHeight (wordX Z) (wordY Z) j
      = ∑ i ∈ range (j + 1), (SkewRestorationClock.Words.support (wordX Z) (wordY Z) .Y i
          + SkewRestorationClock.Words.support (wordX Z) (wordY Z) .X i - 1) := by
    intro Z j
    refine sum_congr rfl fun i _ => ?_
    simp only [SkewRestorationClock.Words.support]; ring
  have total := cwZ.height_span
  rw [hM4, heights] at total
  have h1pos := cwZ.height_pos 1 (by omega)
  rw [heights] at h1pos
  have rc := read C χ.D hports
  have e36 : SkewRestorationClock.Words.support (wordX C) (wordY C) m 3 = 1 ∧
      SkewRestorationClock.Words.support (wordX C) (wordY C) m 6 = 0 := by
    have b3 : SkewRestorationClock.Words.support (wordX C) (wordY C) m 3 = 0 ∨
        SkewRestorationClock.Words.support (wordX C) (wordY C) m 3 = 1 :=
      support_binary (closedWord_wordX_wordY hC) m (by omega)
    have b6 : SkewRestorationClock.Words.support (wordX C) (wordY C) m 6 = 0 ∨
        SkewRestorationClock.Words.support (wordX C) (wordY C) m 6 = 1 :=
      support_binary (closedWord_wordX_wordY hC) m (by omega)
    have pr : ∀ j ≤ 4, SkewRestorationClock.Words.support (wordX χ.D) (wordY χ.D) .Y j
        + SkewRestorationClock.Words.support (wordX χ.D) (wordY χ.D) .X j
          = SkewRestorationClock.Words.support (wordX C) (wordY C) m (j * 2)
            + SkewRestorationClock.Words.support (wordX C) (wordY C) m (j * 2 + 1) := by
      intro j hj
      rw [← (rc j hj).1, ← (rc j hj).2]
      rcases st with ⟨ht', hs'⟩ | ⟨ht', hs'⟩ <;> rw [ht', hs'] <;>
        simp only [Nat.add_zero] <;> ring
    simp only [sum_range_succ, sum_range_zero, zero_add] at total h1pos
    rw [pr 0 (by omega), pr 1 (by omega), pr 2 (by omega), pr 3 (by omega),
      pr 4 (by omega)] at total
    rw [pr 0 (by omega), pr 1 (by omega)] at h1pos
    norm_num at total h1pos c8 c9
    omega
  -- the two outers are coequal, so the outer of the mate has the same words
  have cwZ' := closedWord_wordX_wordY hχ'.1
  set u0 : Fin 5 → Bool := fun j =>
    decide (SkewRestorationClock.Words.support (wordX χ.D) (wordY χ.D) .Y j = 1) with hu0
  set w0 : Fin 5 → Bool := fun j =>
    decide (SkewRestorationClock.Words.support (wordX χ.D) (wordY χ.D) .X j = 1) with hw0
  set u : Fin 5 → Bool := fun j =>
    decide (SkewRestorationClock.Words.support (wordX χ'.D) (wordY χ'.D) .Y j = 1) with hu
  set w : Fin 5 → Bool := fun j =>
    decide (SkewRestorationClock.Words.support (wordX χ'.D) (wordY χ'.D) .X j = 1) with hw
  have values : ∀ (j : ℕ), j ≤ 4 →
      SkewRestorationClock.Words.support (wordX χ.D) (wordY χ.D) .Y j
          = SkewRestorationClock.Words.support (wordX C) (wordY C) m (j * 2 + t) ∧
        SkewRestorationClock.Words.support (wordX χ.D) (wordY χ.D) .X j
          = SkewRestorationClock.Words.support (wordX C) (wordY C) m (j * 2 + s) :=
    fun j hj => ⟨(rc j hj).1.symm, (rc j hj).2.symm⟩
  have table : ∀ k < 10, SkewRestorationClock.Words.support (wordX C) (wordY C) m k
      = if k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 7 then 1 else 0 := by
    intro k hk
    have c4' := c4.trans c1
    have c7' := c7.trans c1
    have c8' : SkewRestorationClock.Words.support (wordX C) (wordY C) m 8 = 0 := c8
    have c9' : SkewRestorationClock.Words.support (wordX C) (wordY C) m 9 = 0 := c9
    have c2' := c2.trans c8'
    have c5' := c5.trans c8'
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [c0, c1, c2', e36.1, c4', c5', e36.2, c7', c8', c9']
  have refs : (u0 = refU ∧ w0 = refV) ∨ (u0 = refV ∧ w0 = refU) := by
    have shape : ∀ (k : Label) (p : ℕ), p ≤ 1 →
        (∀ j : ℕ, j ≤ 4 →
          SkewRestorationClock.Words.support (wordX χ.D) (wordY χ.D) k j
            = SkewRestorationClock.Words.support (wordX C) (wordY C) m (j * 2 + p)) →
        (fun j : Fin 5 => decide
            (SkewRestorationClock.Words.support (wordX χ.D) (wordY χ.D) k j = 1))
          = fun j : Fin 5 => decide ((if j.val * 2 + p = 0 ∨ j.val * 2 + p = 1 ∨
              j.val * 2 + p = 3 ∨ j.val * 2 + p = 4 ∨ j.val * 2 + p = 7 then (1 : ℤ) else 0)
              = 1) := by
      intro k p hp h
      funext j
      have := j.isLt
      rw [h j.val (by omega), table _ (by omega)]
    have sY : ∀ p ≤ 1, t = p → u0 = fun j : Fin 5 => decide ((if j.val * 2 + p = 0 ∨
        j.val * 2 + p = 1 ∨ j.val * 2 + p = 3 ∨ j.val * 2 + p = 4 ∨ j.val * 2 + p = 7
        then (1 : ℤ) else 0) = 1) := fun p hp e =>
      shape .Y p hp fun j hj => by rw [← e]; exact (values j hj).1
    have sX : ∀ p ≤ 1, s = p → w0 = fun j : Fin 5 => decide ((if j.val * 2 + p = 0 ∨
        j.val * 2 + p = 1 ∨ j.val * 2 + p = 3 ∨ j.val * 2 + p = 4 ∨ j.val * 2 + p = 7
        then (1 : ℤ) else 0) = 1) := fun p hp e =>
      shape .X p hp fun j hj => by rw [← e]; exact (values j hj).2
    rcases st with ⟨ht', hs'⟩ | ⟨ht', hs'⟩
    · refine Or.inl ⟨(sY 0 (by omega) ht').trans ?_, (sX 1 le_rfl hs').trans ?_⟩ <;>
        decide +kernel
    · refine Or.inr ⟨(sY 1 le_rfl ht').trans ?_, (sX 0 (by omega) hs').trans ?_⟩ <;>
        decide +kernel
  have zbin : ∀ (Z : Diagram), IsConnectedSkew Z → span Z = 4 → ∀ (k : Label) (j : Fin 5),
      SkewRestorationClock.Words.support (wordX Z) (wordY Z) k j = 0 ∨
        SkewRestorationClock.Words.support (wordX Z) (wordY Z) k j = 1 := by
    intro Z hZ hsZ k j
    exact support_binary (closedWord_wordX_wordY hZ) k (by have := j.isLt; omega)
  have counts : ∀ (k : Label) (p q : Fin 5 → Bool),
      (∀ j : Fin 5, p j = true ↔
        SkewRestorationClock.Words.support (wordX χ.D) (wordY χ.D) k j = 1) →
      (∀ j : Fin 5, q j = true ↔
        SkewRestorationClock.Words.support (wordX χ'.D) (wordY χ'.D) k j = 1) →
      count q = count p := by
    intro k p q hp hq
    have len : ∀ (r : Fin 5 → Bool) (Z : Diagram), IsConnectedSkew Z → span Z = 4 →
        (∀ j : Fin 5, r j = true ↔
          SkewRestorationClock.Words.support (wordX Z) (wordY Z) k j = 1) →
        (count r : ℤ) = ∑ i ∈ range (span χ.D + 1),
          SkewRestorationClock.Words.support (wordX Z) (wordY Z) k i := by
      intro r Z hZ hsZ hr
      rw [hM4, ← Fin.sum_univ_eq_sum_range]
      have e : ∀ j : Fin 5, SkewRestorationClock.Words.support (wordX Z) (wordY Z) k j
          = if r j then 1 else 0 := by
        intro j
        cases hrj : r j
        · rcases zbin Z hZ hsZ k j with b0 | b0
          · exact b0
          · have := (hr j).mpr b0
            rw [hrj] at this
            exact absurd this Bool.false_ne_true
        · exact (hr j).mp hrj
      simp only [e]
      have key : ∀ r : Fin 5 → Bool, (count r : ℤ) = ∑ j : Fin 5, if r j then (1 : ℤ) else 0 := by
        decide +kernel
      exact key r
    have e := sum_support_eq hχ.1 hχ'.1 houter k
    rw [← len p χ.D hχ.1 hM4 hp, ← len q χ'.D hχ'.1 hM4' hq] at e
    exact_mod_cast e.symm
  have iff : ∀ (p : Fin 5 → Prop) [DecidablePred p] (j : Fin 5),
      decide (p j) = true ↔ p j := fun p _ j => decide_eq_true_iff
  have hcu : count u = count u0 := counts .Y u0 u (fun j => decide_eq_true_iff)
    fun j => decide_eq_true_iff
  have hcw : count w = count w0 := counts .X w0 w (fun j => decide_eq_true_iff)
    fun j => decide_eq_true_iff
  have ev : val u w = val u0 w0 := by
    have e0 := eval_cellSchur hχ.1 hM4 u0 w0 (fun j => decide_eq_true_iff)
      fun j => decide_eq_true_iff
    have e' := eval_cellSchur hχ'.1 hM4' u w (fun j => decide_eq_true_iff)
      fun j => decide_eq_true_iff
    rw [← houter, e0] at e'
    exact_mod_cast e'.symm
  have head : ∀ (Z : Diagram) (k : Label),
      SkewRestorationClock.Words.support (wordX Z) (wordY Z) k 0 = 1 := by
    intro Z k
    cases k <;> simp [SkewRestorationClock.Words.support, wordX_zero, wordY_zero]
  have cap : ∀ (k : Label),
      SkewRestorationClock.Words.support (wordX χ'.D) (wordY χ'.D) k 4 = 0 := by
    intro k
    have c := cwZ'.cap_span
    rw [hM4'] at c
    cases k <;> simp [SkewRestorationClock.Words.support, c.1, c.2]
  have uw : u = u0 ∧ w = w0 := by
    refine (separate u0 w0 refs u w (decide_eq_true (head χ'.D .Y))
      (decide_eq_true (head χ'.D .X)) (decide_eq_false (by
        change ¬ SkewRestorationClock.Words.support (wordX χ'.D) (wordY χ'.D) .Y 4 = 1
        rw [cap]; exact zero_ne_one))
      (decide_eq_false (by
        change ¬ SkewRestorationClock.Words.support (wordX χ'.D) (wordY χ'.D) .X 4 = 1
        rw [cap]; exact zero_ne_one)) hcu hcw fun j hj => ?_).resolve_right fun h => h ev
    have pos := cwZ'.height_pos j (by
      rw [hM4']
      have := j.isLt
      have : j.val ≠ 4 := fun h => hj (Fin.ext h)
      omega)
    rw [heights] at pos
    have e : ∀ (k : Label) (i : ℕ), i < 5 →
        SkewRestorationClock.Words.support (wordX χ'.D) (wordY χ'.D) k i
          = if (SkewRestorationClock.Words.support (wordX χ'.D) (wordY χ'.D) k i = 1) then 1
            else 0 := by
      intro k i hi
      rcases zbin χ'.D hχ'.1 hM4' k ⟨i, hi⟩ with b0 | b0 <;> rw [show (⟨i, hi⟩ : Fin 5).val = i
        from rfl] at b0 <;> simp [b0]
    have key : height u w j = ∑ i ∈ range (j.val + 1),
        (SkewRestorationClock.Words.support (wordX χ'.D) (wordY χ'.D) .Y i
          + SkewRestorationClock.Words.support (wordX χ'.D) (wordY χ'.D) .X i - 1) := by
      have img : (Finset.Iic j).image Fin.val = range (j.val + 1) := by
        ext i
        simp only [mem_image, mem_Iic, mem_range]
        constructor
        · rintro ⟨a', ha', rfl⟩
          have : a'.val ≤ j.val := ha'
          omega
        · intro hi
          have := j.isLt
          exact ⟨⟨i, by omega⟩, Fin.le_def.mpr (show i ≤ j.val by omega), rfl⟩
      rw [← img, sum_image fun a' _ b' _ h => Fin.val_injective h]
      refine sum_congr rfl fun i _ => ?_
      rw [e .Y i i.isLt, e .X i i.isLt]
      simp only [hu, hw, decide_eq_true_iff]
    rw [key]
    exact pos
  -- hence the mate is the word itself
  have rd := read D χ'.D portsD
  have allm : ∀ j ≤ 4, ∀ r' ≤ 1,
      SkewRestorationClock.Words.support (wordX D) (wordY D) m (j * 2 + r')
        = SkewRestorationClock.Words.support (wordX C) (wordY C) m (j * 2 + r') := by
    intro j hj r' hr'
    have eq : ∀ (k : Label),
        SkewRestorationClock.Words.support (wordX χ'.D) (wordY χ'.D) k j
          = SkewRestorationClock.Words.support (wordX χ.D) (wordY χ.D) k j := by
      intro k
      have key : ∀ (p q : Fin 5 → Bool) (Z Z' : Diagram), IsConnectedSkew Z → span Z = 4 →
          IsConnectedSkew Z' → span Z' = 4 →
          (∀ i : Fin 5, p i = true ↔
            SkewRestorationClock.Words.support (wordX Z) (wordY Z) k i = 1) →
          (∀ i : Fin 5, q i = true ↔
            SkewRestorationClock.Words.support (wordX Z') (wordY Z') k i = 1) → p = q →
          SkewRestorationClock.Words.support (wordX Z) (wordY Z) k j
            = SkewRestorationClock.Words.support (wordX Z') (wordY Z') k j := by
        intro p q Z Z' hZ hsZ hZ' hsZ' hp hq e
        have h := (hp ⟨j, by omega⟩).symm.trans (e ▸ hq ⟨j, by omega⟩)
        have b1 := zbin Z hZ hsZ k ⟨j, by omega⟩
        have b2 := zbin Z' hZ' hsZ' k ⟨j, by omega⟩
        change _ = 1 ↔ _ = 1 at h
        change _ ∨ _ at b1
        change _ ∨ _ at b2
        simp only at h b1 b2
        omega
      cases k
      · exact key w w0 χ'.D χ.D hχ'.1 hM4' hχ.1 hM4 (fun _ => decide_eq_true_iff)
          (fun _ => decide_eq_true_iff) uw.2
      · exact key u u0 χ'.D χ.D hχ'.1 hM4' hχ.1 hM4 (fun _ => decide_eq_true_iff)
          (fun _ => decide_eq_true_iff) uw.1
    have cases2 : r' = t ∨ r' = s := by omega
    rcases cases2 with rfl | rfl
    · rw [(rd j hj).1, (rc j hj).1, eq]
    · rw [(rd j hj).2, (rc j hj).2, eq]
  have allm' : ∀ i ≤ 9, SkewRestorationClock.Words.support (wordX D) (wordY D) m i
      = SkewRestorationClock.Words.support (wordX C) (wordY C) m i := by
    intro i hi
    have := allm (i / 2) (by omega) (i % 2) (by omega)
    rwa [Nat.div_add_mod' i 2] at this
  have alll : ∀ i ≤ 9, SkewRestorationClock.Words.support (wordX D) (wordY D) l i
      = SkewRestorationClock.Words.support (wordX C) (wordY C) l i := by
    intro i hi
    obtain ⟨-, S, hS, hc⟩ := ht
    have sub : diagramVariesSet C 2 ⊆ S := by
      intro v hv
      obtain ⟨hr, hvar⟩ := mem_variesSet.mp hv
      by_contra hvS
      obtain ⟨c, hc'⟩ := hc v.1 v.2 hr hvS
      refine not_varies_iff.mpr (fun i j hi hj hir hjr => ?_) hvar
      rw [(hc' i hi hir).1, (hc' j hj hjr).1]
    have eS : diagramVariesSet C 2 = S := eq_of_subset_of_card_le sub (by omega)
    obtain ⟨c, hc'⟩ := hc l (i % 2) (Nat.mod_lt _ two_pos) (eS ▸ nv _)
    have h := hc' i (by omega) rfl
    have w1 := h.1
    have w2 := h.2
    cases hlc : l <;> rw [hlc] at w1 w2 <;> simp only [word] at w1 w2 <;>
      simp only [SkewRestorationClock.Words.support, w1, w2]
  have all : ∀ (k : Label), ∀ i ≤ 9, SkewRestorationClock.Words.support (wordX D) (wordY D) k i
      = SkewRestorationClock.Words.support (wordX C) (wordY C) k i := by
    intro k i hi
    have : k = m ∨ k = l := by rw [hl]; cases k <;> cases m <;> simp [Label.swap]
    rcases this with rfl | rfl
    exacts [allm' i hi, alll i hi]
  refine hn.not_same (eq_translate_of_boundary hC hD (hsC.trans hsD.symm) ?_ ?_)
  · ext i
    simp only [boundaryX, mem_filter, mem_range, hsC, hsD]
    refine and_congr_right fun hi => ?_
    have := all .X i (by omega)
    simp only [SkewRestorationClock.Words.support] at this
    omega
  · ext i
    simp only [boundaryY, mem_filter, mem_range, hsC, hsD]
    refine and_congr_right fun hi => ?_
    have := all .Y i (by omega)
    simp only [SkewRestorationClock.Words.support] at this
    omega

/-- **The relocation claim**, from the two cited companion statements and the one case still open
(both marks mixed, on different labels). -/
theorem relocationStatement_of_sibling (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (hop : OppositeMixedStatement) (N : ℕ) :
    RelocationStatement N :=
  have hMC := mixedCommonOuter_of hfix hfaith
  relocationStatement_of hMC (mixedCoprime_of hMC hop (nine_of hMC) N)

end SkewExistenceAyb.Induction
