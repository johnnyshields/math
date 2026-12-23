-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/MarkedChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/MarkedChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/MarkedChart.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.BandChart
import SkewRibbonPeriod.Coincident.Entry.ClockMarked
import SkewRibbonPeriod.Coincident.Entry.StairChart

/-!
# The marked block of the reader source is the bordered band matrix

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `eq:marked-floor`, `lem:coincident-reader`: "Apply the appropriate equation to
the complete normalized marked-band quotient in `eq:marked-floor`").

With the band lists of `reader_marked_lists`, the marked rows of the source (row betas of residue at
most `u`) are exactly the values of `rowBetaV g L τ J`, and the marked columns those of
`colBetaV g τ K L`, each without repetition (`marked_rows_iff`, `marked_cols_iff`,
`rowBetaV_injective`, `colBetaV_injective`).  So the marked block of `ClockEquation.marked_trace`
is `chartMatV g u L τ J K` after reindexing its rows and its columns, and the clock trace of the
marked block is the clock trace of `chartMatV` (`ClockEquation.chart_trace`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Matrix BandLists

namespace MarkedChart

variable {g u L τ κ : ℕ} {Jv Kv : ℕ → Fin (κ + 1) → ℕ}

theorem rowBetaV_injective (hu : u < g) (hτu : τ < u) (hJ : ∀ a, Function.Injective (Jv a))
    (hJu : ∀ a t, Jv a t ≤ u) (hJτ : ∀ t, Jv L t ≠ τ) :
    Function.Injective (rowBetaV (n := Fin (κ + 1)) g L τ Jv) := by
  have hg : 0 < g := by omega
  have key : ∀ (a a' : ℕ) (d d' : ℕ), d < g → d' < g → a * g + d = a' * g + d' → a = a' ∧ d = d' :=
    fun a a' d d' hd hd' h => by
      have h1 := congrArg (· / g) h; have h2 := congrArg (· % g) h
      simp only [Nat.add_comm (a * g), Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hd,
        Nat.div_eq_of_lt hd', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd,
        Nat.mod_eq_of_lt hd', zero_add, Nat.add_comm (a' * g)] at h1 h2
      exact ⟨h1, h2⟩
  rintro (⟨a, t⟩ | ⟨⟩) (⟨a', t'⟩ | ⟨⟩) h <;> simp only [rowBetaV] at h
  · obtain ⟨e1, e2⟩ := key a a' _ _ (by have := hJu a t; omega) (by have := hJu a' t'; omega) h
    have ea : a = a' := Fin.ext e1
    subst ea
    rw [hJ a e2]
  · obtain ⟨e1, e2⟩ := key a L _ _ (by have := hJu a t; omega) (by omega) h
    have : (a : ℕ) = L := e1
    rw [this] at e2; exact absurd e2 (hJτ t)
  · obtain ⟨e1, e2⟩ := key L a' _ _ (by omega) (by have := hJu a' t'; omega) h
    have : (a' : ℕ) = L := e1.symm
    rw [this] at e2; exact absurd e2.symm (hJτ t')
  · rfl

theorem colBetaV_injective (hu : u < g) (hτu : τ < u) (hK : ∀ a, Function.Injective (Kv a))
    (hKu : ∀ a t, Kv a t ≤ u) (hKτ : ∀ t, Kv 0 t ≠ τ) :
    Function.Injective (colBetaV (n := Fin (κ + 1)) g τ Kv L) := by
  have hg : 0 < g := by omega
  have key : ∀ (a a' : ℕ) (d d' : ℕ), d < g → d' < g → a * g + d = a' * g + d' → a = a' ∧ d = d' :=
    fun a a' d d' hd hd' h => by
      have h1 := congrArg (· / g) h; have h2 := congrArg (· % g) h
      simp only [Nat.add_comm (a * g), Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hd,
        Nat.div_eq_of_lt hd', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd,
        Nat.mod_eq_of_lt hd', zero_add, Nat.add_comm (a' * g)] at h1 h2
      exact ⟨h1, h2⟩
  rintro (⟨a, t⟩ | ⟨⟩) (⟨a', t'⟩ | ⟨⟩) h <;> simp only [colBetaV] at h
  · obtain ⟨e1, e2⟩ := key a a' _ _ (by have := hKu a t; omega) (by have := hKu a' t'; omega) h
    have ea : a = a' := Fin.ext e1
    subst ea
    rw [hK a e2]
  · obtain ⟨e1, e2⟩ := key a 0 (Kv a t) τ (by have := hKu a t; omega) (by omega)
      (by rw [h]; ring)
    have ha : a = 0 := Fin.ext e1
    subst ha; exact absurd e2 (hKτ t)
  · obtain ⟨e1, e2⟩ := key 0 a' τ (Kv a' t') (by omega) (by have := hKu a' t'; omega)
      (by rw [← h]; ring)
    have ha : a' = 0 := Fin.ext e1.symm
    subst ha; exact absurd e2.symm (hKτ t')
  · rfl

/-- A natural number at most `L g + u`, `u < g`, is `a g + d` with `a ≤ L`, `d < g`. -/
theorem split_band {x : ℕ} (hu : u < g) (hx : x ≤ L * g + u) :
    x / g ≤ L ∧ x = x / g * g + x % g := by
  have hg : 0 < g := by omega
  refine ⟨?_, by rw [Nat.div_add_mod' x g]⟩
  by_contra h
  have h1 : (L + 1) * g ≤ x / g * g := Nat.mul_le_mul_right _ (by omega)
  have h2 := Nat.div_add_mod' x g
  have h3 : (L + 1) * g = L * g + g := by ring
  omega

/-- **The marked rows are the bordered band rows.**  A row beta `x ≤ L g + u` of residue at most
`u` is a value of `rowBetaV`, and every value of `rowBetaV` is such a row beta. -/
theorem marked_rows_iff {n : ℕ} {P : Profile n} (hu : u < g) (hτu : τ < u)
    (hJu : ∀ a t, Jv a t ≤ u)
    (hmid : ∀ a, 1 ≤ a → a < L → ∀ d : ℕ, d ≤ u →
      ((((a * g + d : ℕ) : ℤ) ∈ Finset.univ.image P.xi ↔ ∃ t, Jv a t = d)))
    (hbot : ∀ d : ℕ, d ≤ u → (((d : ℕ) : ℤ) ∈ Finset.univ.image P.xi ↔ ∃ t, Jv 0 t = d))
    (htop : ∀ d : ℕ, d ≤ u →
      ((((L * g + d : ℕ) : ℤ) ∈ Finset.univ.image P.xi ↔ (∃ t, Jv L t = d) ∨ d = τ)))
    {x : ℕ} (hx : x ≤ L * g + u) :
    ((x : ℤ) ∈ Finset.univ.image P.xi ∧ x % g ≤ u) ↔
      ∃ p, rowBetaV (n := Fin (κ + 1)) g L τ Jv p = x := by
  have hg : 0 < g := by omega
  obtain ⟨haL, hxe⟩ := split_band (L := L) hu hx
  have hmod : x % g < g := Nat.mod_lt _ hg
  constructor
  · rintro ⟨hmem, hr⟩
    set a := x / g
    set d := x % g
    rw [hxe] at hmem
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · rw [ha0, zero_mul, zero_add] at hmem
      obtain ⟨t, ht⟩ := (hbot d hr).mp hmem
      exact ⟨Sum.inl (⟨0, by omega⟩, t), by simp only [rowBetaV]; rw [hxe, ha0]; simp [ht]⟩
    rcases lt_or_eq_of_le haL with haL' | haL'
    · obtain ⟨t, ht⟩ := (hmid a ha0 haL' d hr).mp hmem
      exact ⟨Sum.inl (⟨a, by omega⟩, t), by simp only [rowBetaV]; rw [hxe, ht]⟩
    · rw [haL'] at hmem
      rcases (htop d hr).mp hmem with ⟨t, ht⟩ | ht
      · exact ⟨Sum.inl (⟨L, by omega⟩, t), by simp only [rowBetaV]; rw [hxe, haL', ht]⟩
      · exact ⟨Sum.inr (), by simp only [rowBetaV]; rw [hxe, haL', ht]⟩
  · rintro ⟨(⟨a, t⟩ | ⟨⟩), hp⟩ <;> simp only [rowBetaV] at hp <;> subst hp
    · have hd := hJu a t
      have hm : ((a : ℕ) * g + Jv a t) % g = Jv a t := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨?_, by rw [hm]; exact hd⟩
      rcases Nat.eq_zero_or_pos (a : ℕ) with ha0 | ha0
      · rw [ha0, zero_mul, zero_add]; exact (hbot _ (hJu 0 t)).mpr ⟨t, rfl⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp a.2) with haL' | haL'
      · exact (hmid a ha0 haL' _ hd).mpr ⟨t, rfl⟩
      · rw [haL']; exact (htop _ (hJu L t)).mpr (Or.inl ⟨t, rfl⟩)
    · have hm : (L * g + τ) % g = τ := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      exact ⟨(htop τ hτu.le).mpr (Or.inr rfl), by rw [hm]; exact hτu.le⟩

/-- **The marked columns are the bordered band columns.** -/
theorem marked_cols_iff {n : ℕ} {P : Profile n} (hu : u < g) (hτu : τ < u)
    (hKu : ∀ a t, Kv a t ≤ u)
    (hmid : ∀ a, 1 ≤ a → a < L → ∀ d : ℕ, d ≤ u →
      ((((a * g + d : ℕ) : ℤ) ∈ Finset.univ.image P.zeta ↔ ∃ t, Kv a t = d)))
    (hbot : ∀ d : ℕ, d ≤ u →
      (((d : ℕ) : ℤ) ∈ Finset.univ.image P.zeta ↔ (∃ t, Kv 0 t = d) ∨ d = τ))
    (htop : ∀ d : ℕ, d ≤ u →
      ((((L * g + d : ℕ) : ℤ) ∈ Finset.univ.image P.zeta ↔ ∃ t, Kv L t = d)))
    {x : ℕ} (hx : x ≤ L * g + u) :
    ((x : ℤ) ∈ Finset.univ.image P.zeta ∧ x % g ≤ u) ↔
      ∃ q, colBetaV (n := Fin (κ + 1)) g τ Kv L q = x := by
  have hg : 0 < g := by omega
  obtain ⟨haL, hxe⟩ := split_band (L := L) hu hx
  constructor
  · rintro ⟨hmem, hr⟩
    set a := x / g
    set d := x % g
    rw [hxe] at hmem
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · rw [ha0, zero_mul, zero_add] at hmem
      rcases (hbot d hr).mp hmem with ⟨t, ht⟩ | ht
      · exact ⟨Sum.inl (⟨0, by omega⟩, t), by simp only [colBetaV]; rw [hxe, ha0]; simp [ht]⟩
      · exact ⟨Sum.inr (), by simp only [colBetaV]; rw [hxe, ha0, ht]; simp⟩
    rcases lt_or_eq_of_le haL with haL' | haL'
    · obtain ⟨t, ht⟩ := (hmid a ha0 haL' d hr).mp hmem
      exact ⟨Sum.inl (⟨a, by omega⟩, t), by simp only [colBetaV]; rw [hxe, ht]⟩
    · rw [haL'] at hmem
      obtain ⟨t, ht⟩ := (htop d hr).mp hmem
      exact ⟨Sum.inl (⟨L, by omega⟩, t), by simp only [colBetaV]; rw [hxe, haL', ht]⟩
  · rintro ⟨(⟨a, t⟩ | ⟨⟩), hp⟩ <;> simp only [colBetaV] at hp <;> subst hp
    · have hd := hKu a t
      have hm : ((a : ℕ) * g + Kv a t) % g = Kv a t := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨?_, by rw [hm]; exact hd⟩
      rcases Nat.eq_zero_or_pos (a : ℕ) with ha0 | ha0
      · rw [ha0, zero_mul, zero_add]; exact (hbot _ (hKu 0 t)).mpr (Or.inl ⟨t, rfl⟩)
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp a.2) with haL' | haL'
      · exact (hmid a ha0 haL' _ hd).mpr ⟨t, rfl⟩
      · rw [haL']; exact (htop _ (hKu L t)).mpr ⟨t, rfl⟩
    · exact ⟨(hbot τ hτu.le).mpr (Or.inr rfl),
        by rw [Nat.mod_eq_of_lt (by omega)]; exact hτu.le⟩

/-- The bordered band rows are at most `L g + u`. -/
theorem rowBetaV_le (hτu : τ < u) (hJu : ∀ a t, Jv a t ≤ u)
    (p : (Fin (L + 1) × Fin (κ + 1)) ⊕ Unit) : rowBetaV g L τ Jv p ≤ L * g + u := by
  rcases p with ⟨a, t⟩ | ⟨⟩ <;> simp only [rowBetaV]
  · have := hJu a t
    have : (a : ℕ) * g ≤ L * g := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp a.2)
    omega
  · omega

/-- The bordered band columns are at most `L g + u`. -/
theorem colBetaV_le (hτu : τ < u) (hKu : ∀ a t, Kv a t ≤ u)
    (q : (Fin (L + 1) × Fin (κ + 1)) ⊕ Unit) : colBetaV g τ Kv L q ≤ L * g + u := by
  rcases q with ⟨a, t⟩ | ⟨⟩ <;> simp only [colBetaV]
  · have := hKu a t
    have : (a : ℕ) * g ≤ L * g := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp a.2)
    omega
  · omega

/-- **A bijection carrying one labeling onto another.**  If `f` is injective on `ι`, `F` is
injective on `κι`, and the values of `f` on `ι` are exactly the values of `F`, then there is an
equivalence `ι ≃ κι` intertwining them. -/
theorem exists_equiv_of_range {ι κι : Type*} {f : ι → ℕ} {F : κι → ℕ}
    (hf : Function.Injective f) (hF : Function.Injective F) (hfF : ∀ i, ∃ p, F p = f i)
    (hFf : ∀ p, ∃ i, f i = F p) : ∃ e : κι ≃ ι, ∀ p, f (e p) = F p := by
  choose c hc using hfF
  have hinj : Function.Injective c := fun i i' h => hf (by rw [← hc i, ← hc i', h])
  have hsurj : Function.Surjective c := fun p => by
    obtain ⟨i, hi⟩ := hFf p
    exact ⟨i, hF (by rw [hc, hi])⟩
  refine ⟨(Equiv.ofBijective c ⟨hinj, hsurj⟩).symm, fun p => ?_⟩
  have := hc ((Equiv.ofBijective c ⟨hinj, hsurj⟩).symm p)
  rw [Equiv.ofBijective_apply_symm_apply c ⟨hinj, hsurj⟩ p] at this
  exact this.symm

end MarkedChart

section Reader

open MarkedChart

variable {K : Type*} [Field K] [Algebra ℚ K]
variable {S : Diagram} {χ : Chart} {A B g u m j k L r : ℕ}

/-- **The clock trace on the bordered band matrix.**  For a reader source with a clock equation
there are the band lists `J_a`, `K_a` of `reader_marked_lists` (one size `κ + 1`, determinant `φ`,
caps carrying internal band lists, `τ` the phase) such that, at every specialization of the low
and port variables at which the top matrix of `S` is nonsingular, the bordered band matrix
`chartMatV g u L τ J K` is nonsingular and one of the three clock traces of it vanishes. -/
theorem ClockEquation.chart_trace (hR : ReaderData S χ A B g u m j k L r)
    (hc : ClockEquation S B g r) (lo x : ℕ → K) :
    ∃ (φ : Lambda) (τ κ : ℕ) (Jv Kv : ℕ → Fin (κ + 1) → ℕ),
      0 < τ ∧ τ < u ∧ phaseS χ.ω = τ ∧
      (∀ a, StrictAnti (Jv a)) ∧ (∀ a, StrictAnti (Kv a)) ∧
      (∀ a t, Kv a t < Jv a t) ∧ (∀ a (t : Fin κ), Kv a t.castSucc ≤ Jv a t.succ) ∧
      (∀ a t, Jv a t ≤ u) ∧ (∀ a, Jv a 0 = u) ∧ (∀ a, Kv a (Fin.last κ) = 0) ∧
      (∀ a, betaDet (fun t => (Jv a t : ℤ)) (fun t => (Kv a t : ℤ)) = φ) ∧
      (∀ t, Kv 0 t ≠ τ) ∧ (∀ t, Jv L t ≠ τ) ∧
      (∀ a, Jv a = Jv (capBand A L a) ∧ Kv a = Kv (capBand A L a)) ∧
      ∃ (n : ℕ) (ρ κ' : Fin (n + 1) → ℕ),
        ∃ lam ∈ ({some ((r * g : ℕ) : ℚ), some (-((r * g : ℕ) : ℚ)), none} : Finset (Option ℚ)),
          IsUnit (Matrix.of fun i j => topE g u lo x (ρ i) (κ' j)).det →
            IsUnit (chartMatV g u L τ Jv Kv lo x).det ∧
            ∑ p, ∑ q, shiftE B g u lo x lam (rowBetaV g L τ Jv p) (colBetaV g τ Kv L q) *
              (chartMatV g u L τ Jv Kv lo x)⁻¹ q p = 0 := by
  obtain ⟨n, P, v, ρ, κ', hSv, hρ, hκ, e, hmark, -, lam, hlam, H⟩ := hc.marked_trace hR lo x
  obtain ⟨φ, τ, κ, Jv, Kv, hτ0, hτu, hph, hJa, hKa, hlt, hov, hJu, hJ0, hK0, hdet, hmid, hbot,
    hKτ, htop, hJτ, hcap⟩ := reader_marked_lists hR P v hSv
  have hu := hR.width_lt
  have hKu : ∀ a t, Kv a t ≤ u := fun a t => by have := hlt a t; have := hJu a t; omega
  refine ⟨φ, τ, κ, Jv, Kv, hτ0, hτu, hph, hJa, hKa, hlt, hov, hJu, hJ0, hK0, hdet, hKτ, hJτ, hcap,
    n, ρ, κ', lam, hlam, fun hU => ?_⟩
  obtain ⟨hUb, htr⟩ := H hU
  -- the marked rows and columns
  have hsp : P.xi 0 = ((L * g + u : ℕ) : ℤ) := by
    rw [← hR.span_eq, hSv, span_translate, Profile.span_cells]
  have hρle : ∀ i, ρ i ≤ L * g + u := fun i => by
    have := P.xi_strictAnti.antitone (Fin.zero_le i)
    rw [hρ, hsp] at this; exact_mod_cast this
  have hκle : ∀ i, κ' i ≤ L * g + u := fun i => by
    have h1 := P.xi_strictAnti.antitone (Fin.zero_le i)
    have h2 := P.xi_sub_zeta i
    have h3 := P.r_pos i
    have : (κ' i : ℤ) ≤ ((L * g + u : ℕ) : ℤ) := by rw [← hκ i, ← hsp]; omega
    exact_mod_cast this
  have hρinj : Function.Injective ρ := fun i i' h =>
    P.xi_strictAnti.injective (by rw [hρ, hρ, h])
  have hκinj : Function.Injective κ' := fun i i' h =>
    P.zeta_strictAnti.injective (by rw [hκ, hκ, h])
  have rows := fun {x : ℕ} (hx : x ≤ L * g + u) =>
    marked_rows_iff (P := P) (Jv := Jv) hu hτu hJu (fun a h1 h2 d hd => (hmid a h1 h2 d hd).1)
      (fun d hd => (hbot d hd).1) (fun d hd => (htop d hd).1) hx
  have cols := fun {x : ℕ} (hx : x ≤ L * g + u) =>
    marked_cols_iff (P := P) (Kv := Kv) hu hτu hKu (fun a h1 h2 d hd => (hmid a h1 h2 d hd).2)
      (fun d hd => (hbot d hd).2) (fun d hd => (htop d hd).2) hx
  set R := {i : Fin (n + 1) // ρ i % g ≤ u}
  have hRw : ∀ i, ((ρ i : ℕ) : ℤ) ∈ Finset.univ.image P.xi :=
    fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hρ i⟩
  have hCw : ∀ i, ((κ' i : ℕ) : ℤ) ∈ Finset.univ.image P.zeta :=
    fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hκ i⟩
  obtain ⟨eR, heR⟩ := exists_equiv_of_range (ι := R) (f := fun i => ρ i.1)
    (F := rowBetaV (n := Fin (κ + 1)) g L τ Jv)
    (fun i i' h => Subtype.ext (hρinj h))
    (rowBetaV_injective hu hτu (fun a => (hJa a).injective) hJu hJτ)
    (fun i => (rows (hρle i.1)).mp ⟨hRw i.1, i.2⟩)
    (fun p => by
      obtain ⟨hm, hr⟩ := (rows (rowBetaV_le hτu hJu p)).mpr ⟨p, rfl⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
      have e1 : ρ i = rowBetaV g L τ Jv p := by rw [hρ] at hi; exact_mod_cast hi
      exact ⟨⟨i, by rw [e1]; exact hr⟩, e1⟩)
  obtain ⟨eC, heC⟩ := exists_equiv_of_range (ι := R) (f := fun i => κ' (e i.1))
    (F := colBetaV (n := Fin (κ + 1)) g τ Kv L)
    (fun i i' h => Subtype.ext (e.injective (hκinj h)))
    (colBetaV_injective hu hτu (fun a => (hKa a).injective) hKu hKτ)
    (fun i => (cols (hκle _)).mp ⟨hCw _, (hmark i.1).mpr i.2⟩)
    (fun q => by
      obtain ⟨hm, hr⟩ := (cols (colBetaV_le hτu hKu q)).mpr ⟨q, rfl⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
      have e1 : κ' i = colBetaV g τ Kv L q := by rw [hκ] at hi; exact_mod_cast hi
      refine ⟨⟨e.symm i, ?_⟩, by simp only [Equiv.apply_symm_apply]; exact e1⟩
      rw [← hmark, Equiv.apply_symm_apply, e1]; exact hr)
  -- the marked block, reindexed, is the bordered band matrix
  set Mb := (Matrix.of fun i j => topE g u lo x (ρ i) (κ' (e j))).toSquareBlockProp
    fun i => ρ i % g ≤ u with hMb
  have hsub : Mb.submatrix eR eC = chartMatV g u L τ Jv Kv lo x := by
    ext p q
    simp only [hMb, Matrix.submatrix_apply, Matrix.toSquareBlockProp_def, Matrix.of_apply,
      chartMatV]
    rw [heR p, heC q]
  have hdetU : IsUnit (chartMatV g u L τ Jv Kv lo x).det := by
    rw [← hsub, ← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_submatrix_equiv,
      Matrix.isUnit_iff_isUnit_det]
    exact hUb
  refine ⟨hdetU, ?_⟩
  have key := trace_submatrix Mb
    (Matrix.of fun i j : R => shiftE B g u lo x lam (ρ i.1) (κ' (e j.1))) eR eC
  rw [hsub] at key
  simp only [Matrix.submatrix_apply, Matrix.of_apply, heR, heC] at key
  rw [key]
  exact htr

end Reader

end SkewRibbonPeriod
