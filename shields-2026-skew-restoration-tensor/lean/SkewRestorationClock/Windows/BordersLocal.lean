/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersLocal.lean (border matching and window readout)
import SkewRestorationClock.Windows.BordersCuts
import SkewRestorationClock.Windows.BordersSylvester

/-!
# The localization of the border identity

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): "The retained proper matrix is triangular with diagonal `f`.  The entry from
`a_{i-1}` to `b_i` is the monic of the board `Z_i` ... This localization follows from triangularity
on the intervening cuts.  After reduction at `f` the full retained matrix has only these entries on
its diagonal and zeros above it."

The array is `m` with `m ρ c = 0` for `ρ < c`.  The eliminated block `Q` has the rows `Qr` and the
columns `Qc`.  The openings `a 0 < ⋯ < a r` are columns of the full board that are not in `Qc`, the
closings `e 0 < ⋯ < e r` rows that are not in `Qr`; the paper's `b_{i+1}` is `e i`.  The pieces:

* `innerMinor i`: the minor of `Q` on the window `[a i, e i]`;
* `zMinor i`: the minor of `Q` bordered by the row `e i` and the column `a i` on that window, the
  board `Z_{i+1}`;
* the occurrence `i + 1`: the bordered window `[a (i+1), e i]`, whose minor is divisible by `f`.

`border_identity`: if `f` is prime, the minor of `Q` is prime to `f`, and every occurrence is
divisible by `f`, then up to a sign
`det M · ∏ innerMinor ≡ det Q · ∏ zMinor (mod f)`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open Finset Matrix

section Data

variable {R : Type*} [CommRing R]

/-- The positions of a bordered board: the eliminated block `Q`, the openings `a` and the
closings `e`. -/
structure BorderData (m : ℕ → ℕ → R) (Qr Qc : Finset ℕ) (r : ℕ) (a e : ℕ → ℕ) : Prop where
  lower : ∀ ρ c, ρ < c → m ρ c = 0
  card_eq : Qr.card = Qc.card
  a_mono : ∀ i, i < r → a i < a (i + 1)
  e_mono : ∀ i, i < r → e i < e (i + 1)
  open_lt : ∀ i, i < r → a (i + 1) < e i
  next_gt : ∀ i, i + 2 ≤ r → e i < a (i + 2)
  zero_lt : a 0 < e 0
  a_not_mem : ∀ i, i ≤ r → a i ∉ Qc
  e_not_mem : ∀ i, i ≤ r → e i ∉ Qr
  bal_a : ∀ i, i ≤ r → Bal Qr Qc (a i)
  bal_e : ∀ i, i ≤ r → Bal Qr Qc (e i + 1)

/-- The minor of `Q` on the window `[a i, e i]`. -/
noncomputable def innerMinor (m : ℕ → ℕ → R) (Qr Qc : Finset ℕ) (a e : ℕ → ℕ) (i : ℕ) : R :=
  bd m (window Qr (a i) (e i + 1)) (window Qc (a i) (e i + 1))

/-- The minor of `Q` bordered by the row `e i` and the column `a i` on the window `[a i, e i]`. -/
noncomputable def zMinor (m : ℕ → ℕ → R) (Qr Qc : Finset ℕ) (a e : ℕ → ℕ) (i : ℕ) : R :=
  bd m (window (insert (e i) Qr) (a i) (e i + 1)) (window (insert (a i) Qc) (a i) (e i + 1))

/-- The minor of `Q` bordered by the row `e i` and the column `a j`. -/
noncomputable def phiMinor (m : ℕ → ℕ → R) (Qr Qc : Finset ℕ) (a e : ℕ → ℕ) (i j : ℕ) : R :=
  bd m (insert (e i) Qr) (insert (a j) Qc)

end Data

section Insert

theorem below_insert_of_le {S : Finset ℕ} {t x : ℕ} (h : t ≤ x) :
    below (insert x S) t = below S t := by
  ext y
  simp only [below, mem_filter, mem_insert]
  constructor
  · rintro ⟨hy | hy, h2⟩
    · omega
    · exact ⟨hy, h2⟩
  · rintro ⟨hy, h2⟩
    exact ⟨Or.inr hy, h2⟩

theorem below_insert_of_lt {S : Finset ℕ} {t x : ℕ} (h : x < t) :
    below (insert x S) t = insert x (below S t) := by
  ext y
  simp only [below, mem_filter, mem_insert]
  constructor
  · rintro ⟨hy | hy, h2⟩
    · exact Or.inl hy
    · exact Or.inr ⟨hy, h2⟩
  · rintro (hy | ⟨hy, h2⟩)
    · exact ⟨Or.inl hy, hy ▸ h⟩
    · exact ⟨Or.inr hy, h2⟩

theorem above_insert_of_lt {S : Finset ℕ} {t x : ℕ} (h : x < t) :
    above (insert x S) t = above S t := by
  ext y
  simp only [above, mem_filter, mem_insert]
  constructor
  · rintro ⟨hy | hy, h2⟩
    · omega
    · exact ⟨hy, h2⟩
  · rintro ⟨hy, h2⟩
    exact ⟨Or.inr hy, h2⟩

theorem card_below_insert_of_lt {S : Finset ℕ} {t x : ℕ} (h : x < t) (hx : x ∉ S) :
    (below (insert x S) t).card = (below S t).card + 1 := by
  rw [below_insert_of_lt h, Finset.card_insert_of_notMem]
  intro hm
  exact hx (mem_filter.1 hm).1

end Insert

section Local

variable {R : Type*} [CommRing R] {m : ℕ → ℕ → R} {Qr Qc : Finset ℕ} {r : ℕ} {a e : ℕ → ℕ}

namespace BorderData

theorem a_lt (D : BorderData m Qr Qc r a e) {i j : ℕ} (h : i < j) (hj : j ≤ r) : a i < a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h1 := D.a_mono j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h2 | h2
    · exact lt_trans (ih h2 (by omega)) h1
    · rw [h2]; exact h1

theorem e_lt (D : BorderData m Qr Qc r a e) {i j : ℕ} (h : i < j) (hj : j ≤ r) : e i < e j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h1 := D.e_mono j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h2 | h2
    · exact lt_trans (ih h2 (by omega)) h1
    · rw [h2]; exact h1

theorem a_le_e (D : BorderData m Qr Qc r a e) {i : ℕ} (hi : i ≤ r) : a i < e i := by
  rcases Nat.lt_or_ge i r with h | h
  · exact lt_trans (D.a_mono i h) (D.open_lt i h)
  · have : i = r := by omega
    subst this
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; exact D.zero_lt
    · have h1 := D.open_lt (i - 1) (by omega)
      have h2 := D.e_mono (i - 1) (by omega)
      have : i - 1 + 1 = i := by omega
      rw [this] at h1 h2
      exact lt_trans h1 h2

theorem e_lt_a (D : BorderData m Qr Qc r a e) {i j : ℕ} (h : i + 2 ≤ j) (hj : j ≤ r) :
    e i < a j := by
  rcases Nat.lt_or_ge (i + 2) j with h2 | h2
  · exact lt_trans (D.next_gt i (by omega)) (D.a_lt h2 hj)
  · have : j = i + 2 := by omega
    subst this
    exact D.next_gt i hj

/-- Rows bordered at `e i`, columns at `a j` with `j ≥ i + 2`: the minor vanishes. -/
theorem phi_zero (D : BorderData m Qr Qc r a e) {i j : ℕ} (hj : j ≤ r) (h : i + 2 ≤ j) :
    phiMinor m Qr Qc a e i j = 0 := by
  have hlt : e i < a j := D.e_lt_a h hj
  have hei : e i ∉ Qr := D.e_not_mem i (by omega)
  have haj : a j ∉ Qc := D.a_not_mem j hj
  unfold phiMinor
  refine bd_eq_zero_of_cut m _ _ (a j) (fun ρ c h1 h2 => D.lower ρ c (lt_of_lt_of_le h1 h2)) ?_
  have h1 : (below (insert (e i) Qr) (a j)).card = (below Qr (a j)).card + 1 :=
    card_below_insert_of_lt hlt hei
  have h2 : below (insert (a j) Qc) (a j) = below Qc (a j) :=
    below_insert_of_le le_rfl
  have h3 := D.bal_a j hj
  unfold Bal at h3
  change (below (insert (a j) Qc) (a j)).card < (below (insert (e i) Qr) (a j)).card
  rw [h2, h1]
  omega

theorem bal_insert_le {S T : Finset ℕ} {t x y : ℕ} (hx : t ≤ x) (hy : t ≤ y) (h : Bal S T t) :
    Bal (insert x S) (insert y T) t := by
  unfold Bal at h ⊢
  rw [below_insert_of_le hx, below_insert_of_le hy]
  exact h

theorem bal_insert_lt {S T : Finset ℕ} {t x y : ℕ} (hx : x < t) (hy : y < t) (hxS : x ∉ S)
    (hyT : y ∉ T) (h : Bal S T t) : Bal (insert x S) (insert y T) t := by
  unfold Bal at h ⊢
  rw [card_below_insert_of_lt hx hxS, card_below_insert_of_lt hy hyT]
  omega

/-- The bordered minor of an occurrence is divisible by `f` when the occurrence block is. -/
theorem phi_next (D : BorderData m Qr Qc r a e) {f : R} {i : ℕ} (hi : i < r)
    (hocc : bd m (window (insert (e i) Qr) (a (i + 1)) (e i + 1))
      (window (insert (a (i + 1)) Qc) (a (i + 1)) (e i + 1)) ∈ Ideal.span {f}) :
    phiMinor m Qr Qc a e i (i + 1) ∈ Ideal.span {f} := by
  have hlt := D.open_lt i hi
  have hei : e i ∉ Qr := D.e_not_mem i (by omega)
  have hai : a (i + 1) ∉ Qc := D.a_not_mem (i + 1) hi
  have hcard : (insert (e i) Qr).card = (insert (a (i + 1)) Qc).card := by
    rw [Finset.card_insert_of_notMem hei, Finset.card_insert_of_notMem hai, D.card_eq]
  have b₁ : Bal (insert (e i) Qr) (insert (a (i + 1)) Qc) (a (i + 1)) :=
    bal_insert_le hlt.le le_rfl (D.bal_a (i + 1) hi)
  have b₂ : Bal (insert (e i) Qr) (insert (a (i + 1)) Qc) (e i + 1) :=
    bal_insert_lt (by omega) (by omega) hei hai (D.bal_e i (by omega))
  unfold phiMinor
  rw [bd_cut3 m D.lower _ _ (t₁ := a (i + 1)) (t₂ := e i + 1) (by omega) hcard b₁ b₂]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hocc)

/-- **The diagonal factorization**: `Φ_ii · inner_i = Z_i · det Q`. -/
theorem phi_diag (D : BorderData m Qr Qc r a e) {i : ℕ} (hi : i ≤ r) :
    phiMinor m Qr Qc a e i i * innerMinor m Qr Qc a e i =
      zMinor m Qr Qc a e i * bd m Qr Qc := by
  have hlt := D.a_le_e hi
  have hei : e i ∉ Qr := D.e_not_mem i hi
  have hai : a i ∉ Qc := D.a_not_mem i hi
  have hcard : (insert (e i) Qr).card = (insert (a i) Qc).card := by
    rw [Finset.card_insert_of_notMem hei, Finset.card_insert_of_notMem hai, D.card_eq]
  have b₁ : Bal (insert (e i) Qr) (insert (a i) Qc) (a i) :=
    bal_insert_le hlt.le le_rfl (D.bal_a i hi)
  have b₂ : Bal (insert (e i) Qr) (insert (a i) Qc) (e i + 1) :=
    bal_insert_lt (by omega) (by omega) hei hai (D.bal_e i hi)
  have h1 := bd_cut3 m D.lower _ _ (t₁ := a i) (t₂ := e i + 1) (by omega) hcard b₁ b₂
  have h2 := bd_cut3 m D.lower Qr Qc (t₁ := a i) (t₂ := e i + 1) (by omega) D.card_eq
    (D.bal_a i hi) (D.bal_e i hi)
  rw [below_insert_of_le hlt.le, below_insert_of_le le_rfl, above_insert_of_lt (by omega),
    above_insert_of_lt (by omega)] at h1
  unfold phiMinor
  rw [h1, h2]
  unfold innerMinor zMinor
  ring

end BorderData

theorem univ_image_fin_eq_range_image (r : ℕ) (g : ℕ → ℕ) :
    (univ : Finset (Fin (r + 1))).image (fun i : Fin (r + 1) => g i) = (range (r + 1)).image g := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.2, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨n, hn⟩, rfl⟩

/-- **The border identity, localized.**  For a prime `f`, a block `Q` of nonzero residue and
occurrences divisible by `f`, the minor of the full board satisfies, up to a sign `ε`,
`ε · det M · ∏ innerMinor ≡ det Q · ∏ zMinor (mod f)`. -/
theorem border_identity [IsDomain R] {f : R} (hf : Prime f) (D : BorderData m Qr Qc r a e)
    (hocc : ∀ i, i < r → bd m (window (insert (e i) Qr) (a (i + 1)) (e i + 1))
      (window (insert (a (i + 1)) Qc) (a (i + 1)) (e i + 1)) ∈ Ideal.span {f})
    (hq : bd m Qr Qc ∉ Ideal.span {f}) :
    ∃ ε : ℤˣ, (ε : R) * bd m (Qr ∪ (range (r + 1)).image e) (Qc ∪ (range (r + 1)).image a) *
      ∏ i ∈ range (r + 1), innerMinor m Qr Qc a e i -
      bd m Qr Qc * ∏ i ∈ range (r + 1), zMinor m Qr Qc a e i ∈ Ideal.span {f} := by
  classical
  have hq0 : bd m Qr Qc ≠ 0 := fun h => hq (h ▸ Ideal.zero_mem _)
  have hbinj : Function.Injective (fun i : Fin (r + 1) => e i) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := D.e_lt (i := i) (j := j) h (by omega)
      simp only at hij
      omega
    · have := D.e_lt (i := j) (j := i) h (by omega)
      simp only at hij
      omega
  have hainj : Function.Injective (fun i : Fin (r + 1) => a i) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := D.a_lt (i := i) (j := j) h (by omega)
      simp only at hij
      omega
    · have := D.a_lt (i := j) (j := i) h (by omega)
      simp only at hij
      omega
  obtain ⟨T, s, hT, hdet⟩ := sylvester_bd m Qr Qc D.card_eq (fun i : Fin (r + 1) => e i)
    (fun i : Fin (r + 1) => a i) hbinj hainj (fun i => D.e_not_mem i (by omega))
    (fun i => D.a_not_mem i (by omega)) hq0
  rw [univ_image_fin_eq_range_image r e, univ_image_fin_eq_range_image r a] at hdet
  choose ε hε using hT
  have hz : ∀ i j : Fin (r + 1), (i : ℕ) + 1 < j → T i j = 0 := by
    intro i j hij
    rw [hε i j, show bd m (insert (e i) Qr) (insert (a j) Qc) = 0 from
      D.phi_zero (i := i) (j := j) (by omega) (by omega), mul_zero]
  have hs : ∀ i j : Fin (r + 1), (i : ℕ) + 1 = j → T i j ∈ Ideal.span {f} := by
    intro i j hij
    have hj : (j : ℕ) = i + 1 := hij.symm
    have hmem := D.phi_next (i := i) (by omega) (hocc i (by omega))
    have : phiMinor m Qr Qc a e i (i + 1) = bd m (insert (e i) Qr) (insert (a j) Qc) := by
      unfold phiMinor
      rw [hj]
    rw [this] at hmem
    rw [hε i j]
    exact Ideal.mul_mem_left _ _ hmem
  have hess := hessenberg_det_sub_prod_mem f T hz hs
  set u : ℤˣ := ∏ i : Fin (r + 1), ε i i with hu
  have hU : ((u : ℤ) : R) = ∏ i : Fin (r + 1), ((ε i i : ℤ) : R) := by
    rw [hu, Units.coe_prod, Int.cast_prod]
  have hprodT : ∏ i, T i i = ((u : ℤ) : R) * ∏ i : Fin (r + 1), phiMinor m Qr Qc a e i i := by
    rw [hU, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hε i i
  have hdiag : (∏ i : Fin (r + 1), phiMinor m Qr Qc a e i i) *
      ∏ i : Fin (r + 1), innerMinor m Qr Qc a e i =
      (∏ i : Fin (r + 1), zMinor m Qr Qc a e i) * bd m Qr Qc ^ (r + 1) := by
    have hd : ∀ i : Fin (r + 1), phiMinor m Qr Qc a e i i * innerMinor m Qr Qc a e i =
        zMinor m Qr Qc a e i * bd m Qr Qc := fun i => D.phi_diag (Nat.lt_succ_iff.1 i.2)
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => hd i,
      Finset.prod_mul_distrib]
    simp
  rw [Fin.prod_univ_eq_prod_range (fun i => zMinor m Qr Qc a e i) (r + 1)] at hdiag
  rw [Fin.prod_univ_eq_prod_range (fun i => innerMinor m Qr Qc a e i) (r + 1)] at hdiag
  set M := bd m (Qr ∪ (range (r + 1)).image e) (Qc ∪ (range (r + 1)).image a) with hM
  set q := bd m Qr Qc with hqdef
  set P := ∏ i : Fin (r + 1), phiMinor m Qr Qc a e i i with hP
  set I := ∏ i ∈ range (r + 1), innerMinor m Qr Qc a e i with hI
  set Z := ∏ i ∈ range (r + 1), zMinor m Qr Qc a e i with hZ
  rw [hdet, hprodT] at hess
  have h1 : q ^ r * ((s : R) * M * I - ((u : ℤ) : R) * q * Z) ∈ Ideal.span {f} := by
    have h2 := Ideal.mul_mem_right I _ hess
    have h3 : ((s : R) * q ^ r * M - ((u : ℤ) : R) * P) * I =
        q ^ r * ((s : R) * M * I - ((u : ℤ) : R) * q * Z) := by
      have : P * I = Z * q ^ (r + 1) := hdiag
      calc ((s : R) * q ^ r * M - ((u : ℤ) : R) * P) * I
          = (s : R) * q ^ r * M * I - ((u : ℤ) : R) * (P * I) := by ring
        _ = _ := by rw [this]; ring
    rw [h3] at h2
    exact h2
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  have h4 : (s : R) * M * I - ((u : ℤ) : R) * q * Z ∈ Ideal.span {f} := by
    rcases hprime.mem_or_mem h1 with h | h
    · exact absurd (hprime.mem_of_pow_mem r h) hq
    · exact h
  refine ⟨s * u⁻¹, ?_⟩
  have hinv : (((u⁻¹ : ℤˣ) : ℤ) : R) * ((u : ℤ) : R) = 1 := by
    have h' := congrArg (fun w : ℤˣ => ((w : ℤ) : R)) (inv_mul_cancel u)
    simpa only [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] using h'
  have h5 := Ideal.mul_mem_left (Ideal.span {f}) (((u⁻¹ : ℤˣ) : ℤ) : R) h4
  have h6 : (((u⁻¹ : ℤˣ) : ℤ) : R) * ((s : R) * M * I - ((u : ℤ) : R) * q * Z) =
      (((s * u⁻¹ : ℤˣ) : ℤ) : R) * M * I - q * Z := by
    simp only [Units.val_mul, Int.cast_mul]
    linear_combination (-(q * Z)) * hinv
  rw [h6] at h5
  exact h5

end Local

end SkewRestorationClock.Windows
