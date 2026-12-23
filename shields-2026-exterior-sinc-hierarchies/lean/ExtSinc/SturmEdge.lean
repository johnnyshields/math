/-
# The edge hypothesis and the endpoint positivity are the same statement

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §7
`cor:staircase-critical-positive` and `thm:main-hierarchy` (i).

`Main.main_endpoint_pos` proves `D_{n,k}(p_r) > 0` from the confinement of the parameter
zeros, `∀ x ∈ (staircaseReduced d k n).roots, x < p_r`, which is `thm:hierarchy`'s
`ρ^{(k)}_{n,1} < p_r`.  The paper derives the positivity from the confinement in exactly
that direction.  What is proved here is that on a strict Sturm array the implication runs
both ways, uniformly in `n`:

* `roots_lt_of_eval_pos` — if `Q m(p) > 0` at every level `m`, then every zero of every
  `Q m` lies below `p`.  The induction is one step of interlacing: the zeros of `Q (m+1)`
  below its top are each below a zero of `Q m`, so the confinement at level `m` leaves only
  the top zero of `Q (m+1)` in question, and the alternation `gapSign` sends `p` above the
  first `m` zeros to the sign `-Q(m+1)(p)`.
* `eval_pos_of_roots_lt` — the paper's own direction, at a single level.

`staircase_edge_iff` is the two together for `P_{n,k}` at odd rank: the hypothesis `hedge`
of `main_endpoint_pos` and the conclusion `cor:staircase-critical-positive` are equivalent.

**What this settles about `hedge`.**  Interlacing does not close it.  Under the Sturm
hypotheses the hypothesis is not merely sufficient for the conclusion it is used to prove
but equivalent to it, so no argument from the Sturm structure alone can discharge it — the
input has to be the analytic identification of the edge, `thm:hierarchy`, which fixes
`lim_n ρ^{(k)}_{n,1} = p_r` and is what `p_r < 1` makes a genuine constraint.  The
confinement already available without any analysis is `x < 1`
(`PencilSpectrum.roots_staircaseReduced_mem_Ico`), and `p_r = 1/(1 - f(τ̂_r))` with
`f(τ̂_r) < 0` lies strictly inside `(0,1)`, so that bound never reaches `p_r`.

Sorry-free and axiom-clean.
-/
import ExtSinc.StaircaseSturm

namespace ExtSinc

open Polynomial

namespace SturmArray

variable {Q : ℕ → Polynomial ℝ} {u v : ℝ}

/-- **The paper's direction, at one level.**  A member of a Sturm family whose zeros all
lie below an interior point is positive there: the point sits in the top gap, where
`gapSign` reads `(-1)^0`. -/
theorem eval_pos_of_roots_lt (h : IsSturmFamily Q u v) {p : ℝ} (hp : p ∈ Set.Ioo u v)
    (m : ℕ) (hlt : ∀ t : ℝ, (Q m).eval t = 0 → t < p) : 0 < (Q m).eval p := by
  obtain ⟨x, hx⟩ := exists_isSturmRoots h m
  have h1 := hx.gapSign m le_rfl p hp (fun i _ => hlt _ (hx.isRoot i)) (fun i hi => by omega)
  simpa using h1

/-- **The converse, from the whole family.**  If every member is positive at an interior
point `p`, then every zero of every member lies below `p`.

At level `m + 1` the interlacing puts each zero but the top below a zero of `Q m`, which
the inductive hypothesis has already placed below `p`.  Were the top zero above `p`, the
alternation would make `Q (m+1)(p)` negative. -/
theorem roots_lt_of_eval_pos (h : IsSturmFamily Q u v) {p : ℝ} (hp : p ∈ Set.Ioo u v)
    (hpos : ∀ m, 0 < (Q m).eval p) :
    ∀ m : ℕ, ∀ t : ℝ, (Q m).eval t = 0 → t < p := by
  intro m
  induction m with
  | zero =>
    intro t ht
    obtain ⟨x, hx⟩ := exists_isSturmRoots h 0
    obtain ⟨i, -⟩ := hx.exhaust t ht
    exact i.elim0
  | succ m ih =>
    obtain ⟨x, hx⟩ := exists_isSturmRoots h m
    obtain ⟨z, hz, hint⟩ := hx.step h
    -- Every zero but the top is below a zero of `Q m`, hence below `p`.
    have hlow : ∀ i : Fin (m + 1), (i : ℕ) < m → z i < p := by
      intro i hi
      have hcast : (⟨(i : ℕ), hi⟩ : Fin m).castSucc = i := by
        apply Fin.ext; simp
      have h1 := (hint ⟨(i : ℕ), hi⟩).1
      rw [hcast] at h1
      exact h1.trans (ih _ (hx.isRoot ⟨(i : ℕ), hi⟩))
    -- The top zero is not above `p`, or the alternation would flip the sign there.
    have htop : z (Fin.last m) < p := by
      rcases lt_trichotomy (z (Fin.last m)) p with hlt | heq | hgt
      · exact hlt
      · exact absurd (heq ▸ hz.isRoot (Fin.last m)) (ne_of_gt (hpos (m + 1)))
      · exfalso
        have hge : ∀ i : Fin (m + 1), m ≤ (i : ℕ) → p < z i := by
          intro i hi
          have : i = Fin.last m := by
            apply Fin.ext
            have := i.isLt
            simp only [Fin.val_last]
            omega
          rw [this]
          exact hgt
        have hsign := hz.gapSign m (by omega) p hp (fun i hi => hlow i hi) hge
        rw [show m + 1 - m = 1 by omega, pow_one] at hsign
        nlinarith [hpos (m + 1)]
    intro t ht
    obtain ⟨i, rfl⟩ := hz.exhaust t ht
    rcases lt_or_ge (i : ℕ) m with hi | hi
    · exact hlow i hi
    · have : i = Fin.last m := by
        apply Fin.ext
        have := i.isLt
        simp only [Fin.val_last]
        omega
      rw [this]
      exact htop

/-- **The confinement and the endpoint positivity are equivalent.**  For a Sturm family and
an interior point, "every zero of every member lies below `p`" and "every member is positive
at `p`" say the same thing. -/
theorem roots_lt_iff_eval_pos (h : IsSturmFamily Q u v) {p : ℝ} (hp : p ∈ Set.Ioo u v) :
    (∀ m : ℕ, ∀ t : ℝ, (Q m).eval t = 0 → t < p) ↔ ∀ m : ℕ, 0 < (Q m).eval p :=
  ⟨fun hlt m => eval_pos_of_roots_lt h hp m (hlt m),
   fun hpos => roots_lt_of_eval_pos h hp hpos⟩

end SturmArray

/-! ### The staircase form -/

/-- **`hedge` and `cor:staircase-critical-positive` are the same hypothesis.**  At odd rank
and for `p` in `(0,1)`, the confinement of the parameter zeros of every `P_{n,k}` below `p`
is equivalent to positivity of every `D_{n,k}(p)`.

Left to right is `main_endpoint_pos`'s route, and is `PencilSpectrum`'s
`staircaseMinor_pos_of_edge_above_roots` on the Sturm hypotheses.  Right to left is the
content added here, and it is what shows the edge hypothesis cannot be removed by any
further work inside the Sturm structure. -/
theorem staircase_edge_iff {d : ℕ → ℝ} (hd0 : d 0 = 1) {k : ℕ} (hodd : Odd k)
    (hTN : ∀ j n : ℕ, ∀ r, MinorsNonneg r (symbolWindow d j n))
    (hposw : ∀ j n : ℕ, 0 < (symbolWindow d j n).det)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ n, k ≤ n → ∀ x ∈ (staircaseReduced d k n).roots, x < p)
      ↔ ∀ n, k ≤ n → 0 < staircaseMinor p d k n := by
  have hfam := (isStaircaseArray_of_staircase hd0 hodd hTN hposw).isSturmFamily hodd
  have hmem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, hp1⟩
  have hval : ∀ n, k ≤ n →
      (0 < staircaseMinor p d k n ↔ 0 < (staircaseReduced d k n).eval p) := by
    intro n hn
    rw [staircaseMinor_eq_eval d k n hn p]
    refine ⟨fun hx => ?_, fun hx => mul_pos (pow_pos hp0 k) hx⟩
    have hinv := mul_pos (inv_pos.mpr (pow_pos hp0 k)) hx
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (pow_pos hp0 k)), one_mul] at hinv
  constructor
  · intro hlt n hn
    have hnk : n - k + k = n := Nat.sub_add_cancel hn
    have key : 0 < (staircaseReduced d k (n - k + k)).eval p := by
      refine SturmArray.eval_pos_of_roots_lt hfam hmem (n - k) ?_
      intro t ht
      rw [hnk] at ht
      exact hlt n hn t (Polynomial.mem_roots'.mpr
        ⟨staircaseReduced_ne_zero hd0 hn (hposw k n), by rwa [Polynomial.IsRoot.def]⟩)
    rw [hnk] at key
    exact (hval n hn).mpr key
  · intro hpos
    have hall : ∀ m : ℕ, 0 < (staircaseReduced d k (m + k)).eval p := fun m =>
      (hval (m + k) (Nat.le_add_left k m)).mp (hpos (m + k) (Nat.le_add_left k m))
    have hroot := SturmArray.roots_lt_of_eval_pos hfam hmem hall
    intro n hn x hx
    have hnk : n - k + k = n := Nat.sub_add_cancel hn
    refine hroot (n - k) x ?_
    rw [hnk]
    exact Polynomial.IsRoot.eq_zero (Polynomial.isRoot_of_mem_roots hx)

end ExtSinc
