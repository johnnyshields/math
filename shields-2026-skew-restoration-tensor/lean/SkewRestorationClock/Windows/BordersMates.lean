/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersMates.lean (border matching and window readout)
import SkewRestorationClock.Windows.BordersTop

/-!
# The borders of two mates

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): "Thus the multiset of reduced border monics is determined, and so is the multiset
of successive gaps `k_i - s` in `0, a_1, …, a_r, N - s`, not their order."

`MateData f s` is the data of one connected board with the prime `f` of span `s` occurring `r`
times: the eliminated block `Q`, the openings `a_i` and closings `e_i` (`e_i = a_{i+1} + s`), the
occurrences divisible by `f`, and the residues prime to `f`.  Its `r + 1` borders are
`(e_i - a_i, c_i, z_i)` with form `c_i h_{e_i - a_i} + z_i` the minor of `Q` bordered by `e_i` and
`a_i` on the window `[a_i, e_i]`.

`mates_match`: two mates with the same full minor and the same eliminated minor up to a sign modulo
`f` have matched borders: a bijection with the same top letter and the same reduced monic modulo
`f`.  `grid_of_match`: if the borders of the first mate span a fixed residue modulo `p`, so do those
of the second, and every opening of the second is a multiple of `p`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing MvPolynomial Finset

section Signs

/-- A sign: the image of a unit of `ℤ`. -/
def Sg (x : Lambda) : Prop := ∃ u : ℤˣ, ((u : ℤ) : Lambda) = x

theorem Sg.one : Sg 1 := ⟨1, by simp⟩

theorem Sg.mul {x y : Lambda} (hx : Sg x) (hy : Sg y) : Sg (x * y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u * v, by simp⟩

theorem Sg.sq {x : Lambda} (hx : Sg x) : x * x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem Sg.neg_one_pow (n : ℕ) : Sg ((-1 : Lambda) ^ n) := by
  induction n with
  | zero => exact Sg.one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul ⟨-1, by simp⟩

theorem Sg.prod {ι : Type*} (s : Finset ι) (g : ι → Lambda) (h : ∀ i ∈ s, Sg (g i)) :
    Sg (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sg.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Signs

section Windows

theorem window_insert_row {W : Finset ℕ} {e a : ℕ} (h : a ≤ e) :
    window (insert e W) a (e + 1) = insert e (window W a (e + 1)) := by
  ext x
  simp only [window, above, mem_filter, mem_insert]
  constructor
  · rintro ⟨⟨hx | hx, h1⟩, h2⟩
    · exact Or.inl hx
    · exact Or.inr ⟨⟨hx, h1⟩, h2⟩
  · rintro (rfl | ⟨⟨hx, h1⟩, h2⟩)
    · exact ⟨⟨Or.inl rfl, h⟩, by omega⟩
    · exact ⟨⟨Or.inr hx, h1⟩, h2⟩

theorem window_insert_col {W : Finset ℕ} {e a : ℕ} (h : a ≤ e) :
    window (insert a W) a (e + 1) = insert a (window W a (e + 1)) := by
  ext x
  simp only [window, above, mem_filter, mem_insert]
  constructor
  · rintro ⟨⟨hx | hx, h1⟩, h2⟩
    · exact Or.inl hx
    · exact Or.inr ⟨⟨hx, h1⟩, h2⟩
  · rintro (rfl | ⟨⟨hx, h1⟩, h2⟩)
    · exact ⟨⟨Or.inl rfl, le_rfl⟩, by omega⟩
    · exact ⟨⟨Or.inr hx, h1⟩, h2⟩

end Windows

/-- The data of one mate: a connected board with the prime `f` of span `s` occurring `r` times. -/
structure MateData (f : Lambda) (s : ℕ) where
  Qr : Finset ℕ
  Qc : Finset ℕ
  r : ℕ
  a : ℕ → ℕ
  e : ℕ → ℕ
  data : BorderData toep Qr Qc r a e
  e_eq : ∀ i, i < r → e i = a (i + 1) + s
  s_lt : ∀ i, i ≤ r → a i + s < e i
  occ : ∀ i, i < r → bd toep (window (insert (e i) Qr) (a (i + 1)) (e i + 1))
    (window (insert (a (i + 1)) Qc) (a (i + 1)) (e i + 1)) ∈ Ideal.span {f}
  q_ne : bd toep Qr Qc ∉ Ideal.span {f}
  inner_ne : ∀ i, i ≤ r → innerMinor toep Qr Qc a e i ∉ Ideal.span {f}

namespace MateData

variable {f : Lambda} {s : ℕ} (D : MateData f s)

/-- The minor of the full board. -/
noncomputable def fullMinor : Lambda :=
  bd toep (D.Qr ∪ (range (D.r + 1)).image D.e) (D.Qc ∪ (range (D.r + 1)).image D.a)

/-- The minor of the eliminated block. -/
noncomputable def q : Lambda := bd toep D.Qr D.Qc

/-- The coefficient of the top letter of the border `i`. -/
noncomputable def cof (i : ℕ) : Lambda :=
  (-1) ^ (window D.Qr (D.a i) (D.e i + 1)).card * innerMinor toep D.Qr D.Qc D.a D.e i

/-- The top letter of the border `i`. -/
noncomputable def top (i : ℕ) : ℕ+ := (D.e i - D.a i).toPNat'

/-- The rest of the border `i`. -/
noncomputable def rest (i : ℕ) : Lambda :=
  zMinor toep D.Qr D.Qc D.a D.e i - D.cof i * X (D.top i)

/-- The border `i`. -/
noncomputable def border (i : ℕ) : Border := (D.top i, D.cof i, D.rest i)

/-- The borders of the mate. -/
noncomputable def borders : Multiset Border := (range (D.r + 1)).val.map D.border

theorem form_border (i : ℕ) : (D.border i).form = zMinor toep D.Qr D.Qc D.a D.e i := by
  change D.cof i * X (D.top i) + D.rest i = _
  unfold rest
  ring

theorem a_lt_e {i : ℕ} (hi : i ≤ D.r) : D.a i < D.e i := by
  have := D.s_lt i hi
  omega

theorem top_coe {i : ℕ} (hi : i ≤ D.r) : ((D.top i : ℕ+) : ℕ) = D.e i - D.a i := by
  have := D.a_lt_e hi
  unfold top
  rw [Nat.toPNat'_coe]
  simp only [Nat.pos_of_ne_zero (by omega : D.e i - D.a i ≠ 0), ite_true]

theorem window_card_eq {i : ℕ} (hi : i ≤ D.r) :
    (window D.Qr (D.a i) (D.e i + 1)).card = (window D.Qc (D.a i) (D.e i + 1)).card := by
  have h12 : D.a i ≤ D.e i + 1 := by have := D.a_lt_e hi; omega
  have h1 := card_below_add_window D.Qr h12
  have h2 := card_below_add_window D.Qc h12
  have b1 := D.data.bal_a i hi
  have b2 := D.data.bal_e i hi
  unfold Bal at b1 b2
  omega

theorem decomp {i : ℕ} (hi : i ≤ D.r) :
    ∃ R : Lambda, R ∈ supported ℚ (LeSet (((D.e i - D.a i : ℕ) : ℤ) - 1)) ∧
      innerMinor toep D.Qr D.Qc D.a D.e i ∈ supported ℚ (LeSet (((D.e i - D.a i : ℕ) : ℤ) - 1)) ∧
      D.rest i = R := by
  have hlt := D.a_lt_e hi
  have hei : D.e i ∉ D.Qr := D.data.e_not_mem i hi
  have hai : D.a i ∉ D.Qc := D.data.a_not_mem i hi
  have he : ∀ w ∈ window D.Qr (D.a i) (D.e i + 1), w < D.e i := by
    intro w hw
    simp only [window, above, mem_filter] at hw
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hw.2) with h | h
    · exact h
    · exact absurd (h ▸ hw.1.1) hei
  have ha : ∀ w ∈ window D.Qc (D.a i) (D.e i + 1), D.a i < w := by
    intro w hw
    simp only [window, above, mem_filter] at hw
    rcases lt_or_eq_of_le hw.1.2 with h | h
    · exact h
    · exact absurd (h ▸ hw.1.1) hai
  obtain ⟨R, hR, hmin, hdec⟩ := toep_border_decomp (W := window D.Qr (D.a i) (D.e i + 1))
    (W' := window D.Qc (D.a i) (D.e i + 1)) rfl (D.window_card_eq hi).symm he ha hlt (D.top i)
    (D.top_coe hi)
  refine ⟨R, hR, hmin, ?_⟩
  have hz : zMinor toep D.Qr D.Qc D.a D.e i =
      bd toep (insert (D.e i) (window D.Qr (D.a i) (D.e i + 1)))
        (insert (D.a i) (window D.Qc (D.a i) (D.e i + 1))) := by
    unfold zMinor
    rw [window_insert_row hlt.le, window_insert_col hlt.le]
  unfold rest cof
  rw [hz, hdec]
  unfold innerMinor
  ring

theorem valid_border (hfv : ∀ u ∈ f.vars, (u : ℕ) ≤ s) {i : ℕ} (hi : i ≤ D.r) :
    (D.border i).Valid f := by
  obtain ⟨R, hR, hmin, hrest⟩ := D.decomp hi
  have hlt := D.a_lt_e hi
  have hs := D.s_lt i hi
  have hcof : D.cof i ∈ supported ℚ (LeSet (((D.e i - D.a i : ℕ) : ℤ) - 1)) :=
    Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
      hmin
  have hlt' : ∀ {p : Lambda}, p ∈ supported ℚ (LeSet (((D.e i - D.a i : ℕ) : ℤ) - 1)) →
      ∀ u ∈ p.vars, u < D.top i := by
    intro p hp u hu
    have := (mem_supported.1 hp) (Finset.mem_coe.2 hu)
    simp only [LeSet, Set.mem_ofPred_eq] at this
    rw [← PNat.coe_lt_coe, D.top_coe hi]
    omega
  refine ⟨hlt' hcof, ?_, ?_, ?_⟩
  · change ∀ u ∈ (D.rest i).vars, u < D.top i
    rw [hrest]
    exact hlt' hR
  · intro u hu
    change u < D.top i
    rw [← PNat.coe_lt_coe, D.top_coe hi]
    have := hfv u hu
    omega
  · intro hmem
    apply D.inner_ne i hi
    have hsq : ((-1 : Lambda) ^ (window D.Qr (D.a i) (D.e i + 1)).card) *
        ((-1 : Lambda) ^ (window D.Qr (D.a i) (D.e i + 1)).card) = 1 :=
      (Sg.neg_one_pow _).sq
    have : innerMinor toep D.Qr D.Qc D.a D.e i =
        (-1 : Lambda) ^ (window D.Qr (D.a i) (D.e i + 1)).card * D.cof i := by
      unfold cof
      rw [← mul_assoc, hsq, one_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ hmem

/-- The product of the minors of the windows of `Q`. -/
noncomputable def innerProd : Lambda := ∏ i ∈ range (D.r + 1), innerMinor toep D.Qr D.Qc D.a D.e i

/-- The product of the minors of the bordered windows. -/
noncomputable def zProd : Lambda := ∏ i ∈ range (D.r + 1), zMinor toep D.Qr D.Qc D.a D.e i

theorem borders_form_prod : (D.borders.map Border.form).prod = D.zProd := by
  unfold borders zProd
  rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun i _ => ?_)
  exact D.form_border i

theorem borders_cof_prod : ∃ σ : Lambda, Sg σ ∧
    (D.borders.map fun t => t.2.1).prod = σ * D.innerProd := by
  refine ⟨∏ i ∈ range (D.r + 1), (-1 : Lambda) ^ (window D.Qr (D.a i) (D.e i + 1)).card,
    Sg.prod _ _ fun i _ => Sg.neg_one_pow _, ?_⟩
  unfold borders innerProd
  rw [Multiset.map_map, ← Finset.prod_mul_distrib, Finset.prod_eq_multiset_prod]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun i _ => ?_)
  rfl

theorem identity (hf : Prime f) :
    ∃ ε : ℤˣ, ((ε : ℤ) : Lambda) * D.fullMinor * D.innerProd - D.q * D.zProd ∈
      Ideal.span {f} :=
  border_identity hf D.data D.occ D.q_ne

theorem innerProd_ne (hf : Prime f) : D.innerProd ∉ Ideal.span {f} := by
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  unfold innerProd
  rw [Finset.prod_eq_multiset_prod, hprime.multiset_prod_mem_iff_exists_mem]
  rintro ⟨x, hx, hxm⟩
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx
  exact D.inner_ne i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hxm

end MateData

/-- **The signs cancel**: the two border identities and the equality of the eliminated minors
modulo `f` give the congruence of the cross products of bordered and eliminated minors. -/
theorem sign_cancel {f M q₁ q₂ I₁ I₂ P₁ P₂ : Lambda} (hf : Prime f) (e₁ e₂ e₃ : ℤˣ)
    (h₁ : ((e₁ : ℤ) : Lambda) * M * I₁ - q₁ * P₁ ∈ Ideal.span {f})
    (h₂ : ((e₂ : ℤ) : Lambda) * M * I₂ - q₂ * P₂ ∈ Ideal.span {f})
    (h₃ : q₁ - ((e₃ : ℤ) : Lambda) * q₂ ∈ Ideal.span {f}) (hq₂ : q₂ ∉ Ideal.span {f}) :
    P₁ * I₂ - ((e₁ * e₂ * e₃ : ℤˣ) : ℤ) * (P₂ * I₁) ∈ Ideal.span {f} := by
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  have he₂ : ((e₂ : ℤ) : Lambda) * ((e₂ : ℤ) : Lambda) = 1 := Sg.sq ⟨e₂, rfl⟩
  have he₃ : ((e₃ : ℤ) : Lambda) * ((e₃ : ℤ) : Lambda) = 1 := Sg.sq ⟨e₃, rfl⟩
  have hkey : q₂ * (P₁ * I₂ - ((e₁ * e₂ * e₃ : ℤˣ) : ℤ) * (P₂ * I₁)) =
      (-((e₃ : ℤ) : Lambda) * I₂) * (((e₁ : ℤ) : Lambda) * M * I₁ - q₁ * P₁) +
      (-((e₃ : ℤ) : Lambda) * P₁ * I₂) * (q₁ - ((e₃ : ℤ) : Lambda) * q₂) +
      (((e₁ : ℤ) : Lambda) * ((e₂ : ℤ) : Lambda) * ((e₃ : ℤ) : Lambda) * I₁) *
        (((e₂ : ℤ) : Lambda) * M * I₂ - q₂ * P₂) := by
    push_cast
    linear_combination (-q₂ * P₁ * I₂) * he₃ + (-(((e₁ : ℤ) : Lambda) * ((e₃ : ℤ) : Lambda)) *
      M * I₁ * I₂) * he₂
  have hmem : q₂ * (P₁ * I₂ - ((e₁ * e₂ * e₃ : ℤˣ) : ℤ) * (P₂ * I₁)) ∈ Ideal.span {f} := by
    rw [hkey]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h₁)
      (Ideal.mul_mem_left _ _ h₃)) (Ideal.mul_mem_left _ _ h₂)
  exact (hprime.mem_or_mem hmem).resolve_left hq₂

/-- **The borders of two mates are matched.**  Two mates with the same full minor and the same
eliminated minor up to a sign modulo `f` have the same multiset of borders: a bijection with the
same top letter and the same reduced monic modulo `f`. -/
theorem mates_match {f : Lambda} (hf : Prime f) {s : ℕ} (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s)
    (D₁ D₂ : MateData f s) (hMne : D₁.fullMinor ∉ Ideal.span {f})
    (hM : D₁.fullMinor = D₂.fullMinor)
    (hq : ∃ ε : ℤˣ, D₁.q - ((ε : ℤ) : Lambda) * D₂.q ∈ Ideal.span {f}) :
    Multiset.Rel (Border.Related f) D₁.borders D₂.borders := by
  classical
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  obtain ⟨e₁, h₁⟩ := D₁.identity hf
  obtain ⟨e₂, h₂⟩ := D₂.identity hf
  obtain ⟨e₃, h₃⟩ := hq
  rw [← hM] at h₂
  have hT := sign_cancel hf e₁ e₂ e₃ h₁ h₂ h₃ D₂.q_ne
  have hsq₁ : ((e₁ : ℤ) : Lambda) * ((e₁ : ℤ) : Lambda) = 1 := Sg.sq ⟨e₁, rfl⟩
  have hP0 : D₁.zProd ∉ Ideal.span {f} := by
    intro hP
    have h1 : ((e₁ : ℤ) : Lambda) * D₁.fullMinor * D₁.innerProd ∈ Ideal.span {f} := by
      have := Ideal.add_mem _ h₁ (Ideal.mul_mem_left _ D₁.q hP)
      rwa [sub_add_cancel] at this
    have h2 := (hprime.mem_or_mem h1).resolve_right (D₁.innerProd_ne hf)
    apply hMne
    have : D₁.fullMinor = ((e₁ : ℤ) : Lambda) * (((e₁ : ℤ) : Lambda) * D₁.fullMinor) := by
      rw [← mul_assoc, hsq₁, one_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ h2
  obtain ⟨σ₁, hσ₁, hC₁⟩ := D₁.borders_cof_prod
  obtain ⟨σ₂, hσ₂, hC₂⟩ := D₂.borders_cof_prod
  obtain ⟨u₁, rfl⟩ := hσ₁
  obtain ⟨u₂, rfl⟩ := hσ₂
  have hu₁ : ((u₁ : ℤ) : Lambda) * ((u₁ : ℤ) : Lambda) = 1 := Sg.sq ⟨u₁, rfl⟩
  refine monic_matching hf (u₂ * (e₁ * e₂ * e₃) * u₁) _ D₁.borders D₂.borders rfl
    (fun t ht => ?_) (fun t ht => ?_) (by rw [D₁.borders_form_prod]; exact hP0) ?_
  · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ht
    exact D₁.valid_border hfs (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ht
    exact D₂.valid_border hfs (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  · rw [D₁.borders_form_prod, D₂.borders_form_prod, hC₁, hC₂]
    have h3 := Ideal.mul_mem_left (Ideal.span {f}) ((u₂ : ℤ) : Lambda) hT
    have : D₁.zProd * (((u₂ : ℤ) : Lambda) * D₂.innerProd) -
        (((u₂ * (e₁ * e₂ * e₃) * u₁ : ℤˣ) : ℤ) : Lambda) * D₂.zProd *
          (((u₁ : ℤ) : Lambda) * D₁.innerProd) =
        ((u₂ : ℤ) : Lambda) * (D₁.zProd * D₂.innerProd -
          (((e₁ * e₂ * e₃ : ℤˣ) : ℤ) : Lambda) * (D₂.zProd * D₁.innerProd)) := by
      push_cast
      linear_combination (-(((u₂ : ℤ) : Lambda) * ((e₁ : ℤ) : Lambda) * ((e₂ : ℤ) : Lambda) *
        ((e₃ : ℤ) : Lambda) * D₂.zProd * D₁.innerProd)) * hu₁
    rw [this]
    exact h3

section Grid

variable {f : Lambda} {s : ℕ}

/-- The top letters of two mates with matched borders agree as multisets. -/
theorem top_multiset_eq {D₁ D₂ : MateData f s}
    (hrel : Multiset.Rel (Border.Related f) D₁.borders D₂.borders) :
    D₁.borders.map Prod.fst = D₂.borders.map Prod.fst := by
  have h : Multiset.Rel (fun a b : Border => a.1 = b.1) D₁.borders D₂.borders :=
    hrel.mono fun a _ b _ hab => hab.1
  exact Multiset.rel_eq.1 (Multiset.rel_map.2 h)

/-- Every border of the second mate has the span of a border of the first. -/
theorem span_of_match {D₁ D₂ : MateData f s}
    (hrel : Multiset.Rel (Border.Related f) D₁.borders D₂.borders) {i : ℕ} (hi : i ≤ D₂.r) :
    ∃ j ≤ D₁.r, D₁.e j - D₁.a j = D₂.e i - D₂.a i := by
  have h1 : D₂.top i ∈ D₂.borders.map Prod.fst :=
    Multiset.mem_map.2 ⟨D₂.border i, Multiset.mem_map.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩,
      rfl⟩
  rw [← top_multiset_eq hrel] at h1
  obtain ⟨t, ht, htk⟩ := Multiset.mem_map.1 h1
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 ht
  have hj' : j ≤ D₁.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine ⟨j, hj', ?_⟩
  have := congrArg (fun x : ℕ+ => (x : ℕ)) htk
  rw [← D₁.top_coe hj', ← D₂.top_coe hi]
  exact this

/-- **The mate opens on the pitch grid.**  If the spans of the borders of the first mate are
congruent to `w` modulo `p` and so is the span `s` of the prime, every opening of the second mate
whose first opening is `0` is a multiple of `p`. -/
theorem grid_of_match {D₁ D₂ : MateData f s}
    (hrel : Multiset.Rel (Border.Related f) D₁.borders D₂.borders) {p : ℕ} {w : ℤ}
    (hsrc : ∀ j ≤ D₁.r, (p : ℤ) ∣ ((D₁.e j : ℤ) - D₁.a j - w)) (hs : (p : ℤ) ∣ ((s : ℤ) - w))
    (h0 : D₂.a 0 = 0) : ∀ i ≤ D₂.r, (p : ℤ) ∣ (D₂.a i : ℤ) := by
  intro i
  induction i with
  | zero => intro _; simp [h0]
  | succ i ih =>
    intro hi
    have hi' : i ≤ D₂.r := by omega
    have hlt : i < D₂.r := by omega
    obtain ⟨j, hj, hjs⟩ := span_of_match hrel hi'
    have h1 := hsrc j hj
    have hge1 : D₁.a j ≤ D₁.e j := (D₁.a_lt_e hj).le
    have hge2 : D₂.a i ≤ D₂.e i := (D₂.a_lt_e hi').le
    have h2 : ((D₁.e j : ℤ) - D₁.a j) = ((D₂.e i : ℤ) - D₂.a i) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hjs
      simp only [Nat.cast_sub hge1, Nat.cast_sub hge2] at this
      exact this
    rw [h2] at h1
    have h3 := D₂.e_eq i hlt
    have : (D₂.a (i + 1) : ℤ) = (D₂.a i : ℤ) +
        ((((D₂.e i : ℤ) - D₂.a i - w)) - ((s : ℤ) - w)) := by
      have : (D₂.e i : ℤ) = D₂.a (i + 1) + s := by exact_mod_cast h3
      linarith
    rw [this]
    exact dvd_add (ih hi') (dvd_sub h1 hs)

end Grid

end SkewRestorationClock.Windows
