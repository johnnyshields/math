/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.Connected
import SkewExistenceAyb.SortForm.PaddedFormula

/-!
# The parity layout of `subsec:reverse-sort` from the padding construction

"Reorder the padding to put the operands and both selected slots in the first label, with `I` odd,
`J` and the selected slots even and `p` even."

* `exists_parity_padding`: with neutral positions, the listed slots land at positions of any
  prescribed parities, in the first label, with an even period `q` and an odd full block (so
  `N % q` is even).
* `exists_sort_short`: two operand slots of the short family are placed with the receiver at an
  odd residue `r₁`, the donor at an even residue `r₂ < r₁`, and the sort exists: the sorted words
  are connected, coequal, with ratio on the `q`-grid.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction SkewExistenceAyb.Classification

/-- Each item with one neutral position, before or after it according to `f`. -/
def interleave {α : Type*} (f : α → Bool) : List α → List (Option α)
  | [] => []
  | x :: l => (if f x then [some x, none] else [none, some x]) ++ interleave f l

theorem length_interleave {α : Type*} (f : α → Bool) (l : List α) :
    (interleave f l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [interleave, List.length_append, ih, List.length_cons]
    split_ifs <;> simp <;> omega

theorem reduceOption_interleave {α : Type*} (f : α → Bool) (l : List α) :
    (interleave f l).reduceOption = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [interleave, List.reduceOption_append, ih]
    split_ifs <;> rfl

theorem getElem?_interleave {α : Type*} (f : α → Bool) (l : List α) (k : ℕ)
    (hk : k < l.length) :
    (interleave f l)[2 * k + if f l[k] then 0 else 1]? = some (some l[k]) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x l ih =>
    have two : ∀ g : Bool, (if g then [some x, none] else [none, some x]).length = 2 := by
      intro g
      cases g <;> rfl
    rw [interleave]
    cases k with
    | zero =>
      rw [List.getElem_cons_zero, List.getElem?_append_left (by rw [two]; split_ifs <;> omega)]
      cases h : f x <;> simp
    | succ k =>
      have hk' : k < l.length := by simpa using hk
      rw [List.getElem_cons_succ, List.getElem?_append_right (by rw [two]; omega), two,
        show 2 * (k + 1) + (if f l[k] then 0 else 1) - 2
          = 2 * k + if f l[k] then 0 else 1 by omega]
      exact ih k hk'

/-- **The parity layout.**  `D → E` is a nonliteral coequal pair with ratio on the `p`-grid; `lf`
and `ls` list the slots of the two families which are not constant.  For any wanted parities `par`
there are padded words with even period `q` and odd full block length `F`, in which the `k`-th
listed slot occupies, in the first label, the position `s` of each block, `s` odd exactly when
`par` is true. -/
theorem exists_parity_padding {D E : Diagram} (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) (hne : ¬IsTranslate D E) {p : ℕ} (p0 : 0 < p)
    (hgrid : ∀ j ≤ span D, ¬p ∣ j → coeff j (ratio hD hE) = 0)
    (lf ls : List (Label × ℕ)) (ndF : lf.Nodup) (ndS : ls.Nodup)
    (memF : ∀ x ∈ lf, x.2 ≤ span D % p) (memS : ∀ x ∈ ls, span D % p < x.2 ∧ x.2 < p)
    (const : Label → ℕ → ℤ)
    (hconst : ∀ l r, r < p → (l, r) ∉ lf → (l, r) ∉ ls →
      (const l r = 0 ∨ const l r = 1) ∧
        ∀ t, p * t + r ≤ span D →
          bit D l (p * t + r) = const l r ∧ bit E l (p * t + r) = const l r)
    (par : Label × ℕ → Bool) :
    ∃ (q F : ℕ) (A B : Diagram) (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
      Even q ∧ Odd F ∧ F < q ∧ span A = q * (span D / p) + (F - 1) ∧
      span B = q * (span D / p) + (F - 1) ∧ cellSchur A = cellSchur B ∧ ¬IsTranslate A B ∧
      (∀ j ≤ span A, ¬q ∣ j → coeff j (ratio hA hB) = 0) ∧
      (CommonTemplate q A B → CommonTemplate p D E) ∧
      (∀ (k : ℕ) (hk : k < lf.length),
        let s := 2 * p + 1 + (2 * k + if par lf[k] then 0 else 1)
        s < F - 1 ∧ (Odd s ↔ par lf[k] = true) ∧ ∀ t, q * t + s ≤ span A →
          bit A .Y (q * t + s) = bit D lf[k].1 (p * t + lf[k].2) ∧
            bit B .Y (q * t + s) = bit E lf[k].1 (p * t + lf[k].2)) ∧
      ∀ (k : ℕ) (hk : k < ls.length),
        let s := F + (2 * p + 1 + (2 * k + if par ls[k] then 1 else 0))
        s < q ∧ (Odd s ↔ par ls[k] = true) ∧ ∀ t, q * t + s ≤ span A →
          bit A .Y (q * t + s) = bit D ls[k].1 (p * t + ls[k].2) ∧
            bit B .Y (q * t + s) = bit E ls[k].1 (p * t + ls[k].2) := by
  classical
  set cF : ℤ := (span D % p + 1 : ℕ)
    - ∑ x ∈ (({.X, .Y} : Finset Label) ×ˢ range (span D % p + 1)) \ lf.toFinset, const x.1 x.2
    with hcF
  set cS : ℤ := ((p : ℤ) - 1 - (span D % p : ℕ))
    - ∑ x ∈ (({.X, .Y} : Finset Label) ×ˢ Ico (span D % p + 1) p) \ ls.toFinset, const x.1 x.2
    with hcS
  -- one more neutral position in a block when its parity asks for it
  set tF : List (Option (Label × ℕ)) := if Even cF then [none] else [] with htF
  set tS : List (Option (Label × ℕ)) := if Even cS then [none] else [] with htS
  set LF := interleave par lf ++ tF with hLF
  set LS := interleave (fun x => !par x) ls ++ tS with hLS
  have roF : LF.reduceOption = lf := by
    rw [hLF, List.reduceOption_append, reduceOption_interleave, htF]
    split_ifs <;> simp [List.reduceOption]
  have roS : LS.reduceOption = ls := by
    rw [hLS, List.reduceOption_append, reduceOption_interleave, htS]
    split_ifs <;> simp [List.reduceOption]
  have mF : ∀ x, some x ∈ LF ↔ x ∈ lf := fun x => by rw [← List.reduceOption_mem_iff, roF]
  have mS : ∀ x, some x ∈ LS ↔ x ∈ ls := fun x => by rw [← List.reduceOption_mem_iff, roS]
  obtain ⟨q, F, A, B, hA, hB, F0, Fq, roomF, roomS, formF, formS, sA, sB, blockF, blockS, coAB,
      neAB, -, grid, htmp⟩ :=
    exists_padded_formula hD hE co hne p0 hgrid LF LS (roF.symm ▸ ndF) (roS.symm ▸ ndS)
      (fun x h => memF x ((mF x).1 h)) (fun x h => memS x ((mS x).1 h)) const
      (fun l r hr h1 h2 => hconst l r hr (fun c => h1 ((mF _).2 c)) (fun c => h2 ((mS _).2 c)))
  rw [roF] at formF
  rw [roS] at formS
  have lenF : (LF.length : ℤ) = 2 * lf.length + if Even cF then 1 else 0 := by
    rw [hLF, List.length_append, length_interleave, htF]
    split_ifs <;> simp
  have lenS : (LS.length : ℤ) = 2 * ls.length + if Even cS then 1 else 0 := by
    rw [hLS, List.length_append, length_interleave, htS]
    split_ifs <;> simp
  have oddF : Odd (F : ℤ) := by
    have e : (F : ℤ) = 2 * (2 * (p : ℤ) + 1) + (2 * lf.length + if Even cF then 1 else 0) + cF := by
      rw [formF, lenF, hcF]
      ring
    rw [e, Int.odd_iff]
    split_ifs with h <;> rw [Int.even_iff] at h <;> omega
  have oddS : Odd ((q : ℤ) - F) := by
    have e : (q : ℤ) - F
        = 2 * (2 * (p : ℤ) + 1) + (2 * ls.length + if Even cS then 1 else 0) + cS := by
      rw [formS, lenS, hcS]
      ring
    rw [e, Int.odd_iff]
    split_ifs with h <;> rw [Int.even_iff] at h <;> omega
  have oF : Odd F := by exact_mod_cast oddF
  have evenq : Even q := by
    have : Even (q : ℤ) := by
      have := oddS.add_odd oddF
      rwa [sub_add_cancel] at this
    exact_mod_cast this
  have Fm := Nat.odd_iff.1 oF
  -- what sits at a listed position
  have item : ∀ (C : Diagram) (L : List (Option (Label × ℕ))) (x : Label × ℕ) (i t : ℕ),
      L[i]? = some (some x) →
      padBit C p (2 * p + 1) L .Y t (2 * p + 1 + i) = bit C x.1 (p * t + x.2) := by
    intro C L x i t h
    have lt : i < L.length := (List.getElem?_eq_some_iff.1 h).1
    rw [padBit, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, h]
    rfl
  refine ⟨q, F, A, B, hA, hB, evenq, oF, Fq, sA, sB, coAB, neAB, grid, htmp,
    fun k hk => ?_, fun k hk => ?_⟩
  · intro s
    have get : LF[2 * k + if par lf[k] then 0 else 1]? = some (some lf[k]) := by
      have h := getElem?_interleave par lf k hk
      rw [hLF, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
    have il := (List.getElem?_eq_some_iff.1 get).1
    have sF : s < F - 1 := by omega
    refine ⟨sF, ?_, fun t ht => ?_⟩
    · rw [Nat.odd_iff]
      simp only [s]
      cases par lf[k] <;> simp
      all_goals omega
    have h := blockF .Y t s (by omega) ht
    exact ⟨h.1.trans (item D LF _ _ t get), h.2.trans (item E LF _ _ t get)⟩
  · intro s
    have get : LS[2 * k + if par ls[k] then 1 else 0]? = some (some ls[k]) := by
      have h := getElem?_interleave (fun x => !par x) ls k hk
      have e : (2 * k + if (!par ls[k]) then 0 else 1) = 2 * k + if par ls[k] then 1 else 0 := by
        cases par ls[k] <;> rfl
      rw [e] at h
      rw [hLS, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
    have il := (List.getElem?_eq_some_iff.1 get).1
    have sq : s < q := by omega
    refine ⟨sq, ?_, fun t ht => ?_⟩
    · rw [Nat.odd_iff]
      simp only [s]
      cases par ls[k] <;> simp
      all_goals omega
    have h := blockS .Y t (2 * p + 1 + (2 * k + if par ls[k] then 1 else 0)) sq ht
    exact ⟨h.1.trans (item D LS _ _ t get), h.2.trans (item E LS _ _ t get)⟩

/-- **The sort of two short operands, laid out by the padding.**  `y` and `x` are two slots of the
short family.  In the padded words they sit at the residues `r₂ = F + 2p + 1`, even, and
`r₁ = F + 2p + 4`, odd, with `r₂ < r₁`, `q` even and `N % q < r₁` even; the sorted words are
connected and coequal, with ratio on the `q`-grid. -/
theorem exists_sort_short {D E : Diagram} (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) (hne : ¬IsTranslate D E) {p : ℕ} (p0 : 0 < p)
    (hgrid : ∀ j ≤ span D, ¬p ∣ j → coeff j (ratio hD hE) = 0)
    (lf ls : List (Label × ℕ)) {x y : Label × ℕ} (ndF : lf.Nodup) (ndS : (y :: x :: ls).Nodup)
    (memF : ∀ z ∈ lf, z.2 ≤ span D % p)
    (memS : ∀ z ∈ y :: x :: ls, span D % p < z.2 ∧ z.2 < p)
    (const : Label → ℕ → ℤ)
    (hconst : ∀ l r, r < p → (l, r) ∉ lf → (l, r) ∉ y :: x :: ls →
      (const l r = 0 ∨ const l r = 1) ∧
        ∀ t, p * t + r ≤ span D →
          bit D l (p * t + r) = const l r ∧ bit E l (p * t + r) = const l r) :
    ∃ (q r₁ r₂ N : ℕ) (A B D' E' : Diagram) (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
      (hD' : IsConnectedSkew D') (hE' : IsConnectedSkew E'),
      Even q ∧ Odd r₁ ∧ Even r₂ ∧ 0 < r₂ ∧ r₂ < r₁ ∧ r₁ < q ∧ Even (N % q) ∧ N % q < r₁ ∧
      span A = N ∧ span B = N ∧ span D' = N ∧ span E' = N ∧ N / q = span D / p ∧
      cellSchur A = cellSchur B ∧ (CommonTemplate q A B → CommonTemplate p D E) ∧
      (∀ t, q * t + r₁ < N → bit A .Y (q * t + r₁) = bit D x.1 (p * t + x.2) ∧
        bit B .Y (q * t + r₁) = bit E x.1 (p * t + x.2)) ∧
      (∀ t, q * t + r₂ < N → bit A .Y (q * t + r₂) = bit D y.1 (p * t + y.2) ∧
        bit B .Y (q * t + r₂) = bit E y.1 (p * t + y.2)) ∧
      (∀ t, q * t + r₁ < N ↔ q * t + r₂ < N) ∧
      (∀ j ≤ N, ¬q ∣ j → coeff j (ratio hA hB) = 0) ∧
      (∀ k ≤ N, bit D' .X k = bit A .X k) ∧ (∀ k ≤ N, bit E' .X k = bit B .X k) ∧
      (∀ k ≤ N, bit D' .Y k =
        if k < N ∧ k % q = r₁ then min (bit A .Y k) (bit A .Y (k / q * q + r₂))
        else if k < N ∧ k % q = r₂ then max (bit A .Y (k / q * q + r₁)) (bit A .Y k)
        else bit A .Y k) ∧
      (∀ k ≤ N, bit E' .Y k =
        if k < N ∧ k % q = r₁ then min (bit B .Y k) (bit B .Y (k / q * q + r₂))
        else if k < N ∧ k % q = r₂ then max (bit B .Y (k / q * q + r₁)) (bit B .Y k)
        else bit B .Y k) ∧
      cellSchur D' = cellSchur E' ∧ ∀ j ≤ N, ¬q ∣ j → coeff j (ratio hD' hE') = 0 := by
  classical
  obtain ⟨q, F, A, B, hA, hB, evenq, oF, Fq, sA, sB, coAB, -, grid, htmp, -, short⟩ :=
    exists_parity_padding hD hE co hne p0 hgrid lf (y :: x :: ls) ndF ndS memF memS const hconst
      (fun z => decide (z = x))
  have nxy : y ≠ x := fun c => (List.nodup_cons.1 ndS).1 (by rw [c]; exact List.mem_cons_self)
  have Y := short 0 (by simp)
  have X := short 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, nxy, decide_false, decide_true,
    Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add, iff_false, iff_true] at X Y
  set r₂ := F + (2 * p + 1 + 0) with hr₂
  set r₁ := F + (2 * p + 1 + (2 + 1)) with hr₁
  set N := q * (span D / p) + (F - 1) with hN
  have Fm := Nat.odd_iff.1 oF
  obtain ⟨y1, y2, y3⟩ := Y
  obtain ⟨x1, x2, x3⟩ := X
  have r2e : Even r₂ := Nat.not_odd_iff_even.1 y2
  have lt : r₂ < r₁ := by omega
  have r20 : 0 < r₂ := by omega
  have q0 : 0 < q := by omega
  have Nmod : N % q = F - 1 := by
    rw [hN, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have Ndiv : N / q = span D / p := by
    rw [hN, Nat.mul_add_div q0, Nat.div_eq_of_lt (show F - 1 < q by omega), add_zero]
  have evenw : Even (N % q) := by
    rw [Nmod, Nat.even_iff]
    omega
  have ages : ∀ r, F ≤ r → r < q → ∀ t, q * t + r < N ↔ t < span D / p := by
    intro r Fr rq t
    constructor
    · intro h
      by_contra c
      have := Nat.mul_le_mul_left q (show span D / p ≤ t by omega)
      omega
    · intro h
      have := Nat.mul_le_mul_left q (show t + 1 ≤ span D / p by omega)
      rw [mul_add, mul_one] at this
      omega
  have same : ∀ t, q * t + r₁ < N ↔ q * t + r₂ < N := fun t =>
    (ages r₁ (by omega) x1 t).trans (ages r₂ (by omega) y1 t).symm
  have grid' : ∀ j ≤ N, ¬q ∣ j → coeff j (ratio hA hB) = 0 := fun j hj => grid j (sA.symm ▸ hj)
  obtain ⟨D', E', hD', hE', sD', sE', DX, EX, DY, EY, co', grid''⟩ :=
    sort_same_horizon hA hB coAB (N := N) (p := q) (r₁ := r₁) (r₂ := r₂) sA x1 lt r20
      (by omega) (by omega) same grid'
  refine ⟨q, r₁, r₂, N, A, B, D', E', hA, hB, hD', hE', evenq, x2, r2e, r20, lt, x1,
    evenw, by omega, sA, sB, sD', sE', Ndiv, coAB, htmp, fun t ht => x3 t (by omega),
    fun t ht => y3 t (by omega), same, grid', DX, EX, DY, EY, co', grid''⟩

end SkewExistenceAyb.PhaseCoords.SortForm
