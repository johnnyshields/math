/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GeneralMarkSolution
import SkewRestorationBash.Exit.MultipleProfileQuotient

/-!
# Retained columns and rows of any profile whose words are periodic through `M` periods

`general_mark_coframe_solution` reads the retained columns and rows of the composite
`ω.compose D` off its closed words.  The same reading holds for any profile `P` whose closed words
are periodic through `M` periods off the variable slots, with the slots reading `(0, 1)` at the
initial period: the retained columns below `M p` lie on the grid or at a residue of the initial
window, and every retained row `i` of the initial window recurs at `j p + i`, `j < M`.  The profile is
not assumed to be a composite.  This is the form in which the sweep carries the known region: the
words of the numerator are periodic through the periods already returned, and the conclusion is the
`hcol`/`hrow` input of `profile_hprefix` at that many periods.

Open input: the periodicity of the words (`hperX`, `hperY`) and the initial slot values.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

/-- **Retained columns and rows from periodic words.** -/
theorem retained_flags_of_periodic_words {n d p M : ℕ} (hp : 0 < p) (P : CornerGluing.Profile n)
    (hd : (d : ℤ) = (span P.cells : ℤ)) (hMd : M * p ≤ d)
    (HX HY : Set ℤ)
    (hslotX : ∀ r : ℕ, (r : ℤ) ∈ HX → r < p → Xw P.cells (r : ℤ) = 0)
    (hslotY : ∀ r : ℕ, (r : ℤ) ∈ HY → r < p → Yw P.cells (r : ℤ) = 1)
    (hperX : ∀ k : ℕ, 0 < k → k < M * p → 0 < k % p → ((k % p : ℕ) : ℤ) ∉ HX →
      Xw P.cells (k : ℤ) = Xw P.cells ((k % p : ℕ) : ℤ))
    (hperY : ∀ k : ℕ, 0 < k → k < M * p → 0 < k % p → ((k % p : ℕ) : ℤ) ∉ HY →
      Yw P.cells (k : ℤ) = Yw P.cells ((k % p : ℕ) : ℤ))
    (rows cols : Fin n ↪ Fin (d + 1))
    (hrows : ∀ i, ((rows i).val : ℤ) = P.xi i.succ)
    (hcols : ∀ i, ((cols i).val : ℤ) = P.zeta i.castSucc) :
    (∀ k : Fin (d + 1), k ∈ Set.range cols → k.val < M * p →
      k.val % p = 0 ∨ k.val % p ∈ ((Finset.range p).filter fun i : ℕ => 1 ≤ i ∧ Yw P.cells (i : ℤ) = 1)) ∧
    (∀ j, j < M → ∀ i ∈ ((Finset.range p : Finset ℕ).filter fun i : ℕ => 1 ≤ i ∧ Xw P.cells (i : ℤ) = 1),
      ∃ r : Fin n, (rows r).val = j * p + i) := by
  have hbd (i : Fin n) :
      (0 < P.xi i.succ ∧ P.xi i.succ < (span P.cells : ℤ)) ∧
      (0 < P.zeta i.castSucc ∧ P.zeta i.castSucc < (span P.cells : ℤ)) := by
    have htop : (span P.cells : ℤ) = P.xi 0 := by
      change (CornerGluing.span P.cells : ℤ) = _
      rw [P.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
    have hx := P.xi_strictAnti (Fin.succ_pos i)
    rw [← htop] at hx
    have hy := P.zeta_strictAnti (Fin.castSucc_lt_last i)
    rw [P.zeta_last] at hy
    exact ⟨⟨P.xi_pos _, hx⟩, ⟨hy, (P.zeta_le_xi_succ i).trans_lt hx⟩⟩
  constructor
  · intro k hk hkM
    obtain ⟨i, hi⟩ := hk
    have hkz : (k.val : ℤ) = P.zeta i.castSucc := by rw [← hi]; exact hcols i
    have hb := (hbd i).2
    rw [← hkz] at hb
    have hflag := (original_profile_proper_flag_words P hb.1 hb.2).2.mp ⟨i, hkz.symm⟩
    by_cases h0 : k.val % p = 0
    · exact Or.inl h0
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp),
        Nat.pos_of_ne_zero h0, ?_⟩
      by_cases hs : ((k.val % p : ℕ) : ℤ) ∈ HY
      · exact hslotY _ hs (Nat.mod_lt _ hp)
      · have hk0 : 0 < k.val := by
          have : (0 : ℤ) < k.val := hb.1
          exact_mod_cast this
        rw [← hperY k.val hk0 hkM (Nat.pos_of_ne_zero h0) hs]
        exact hflag
  · intro j hj i hi
    obtain ⟨hi1, hi2, hiX⟩ := (by simpa [Finset.mem_filter, Finset.mem_range] using hi :
      i < p ∧ 1 ≤ i ∧ Xw P.cells (i : ℤ) = 1)
    have hjM : j * p + i < M * p := by nlinarith
    have hk0 : (0 : ℤ) < ((j * p + i : ℕ) : ℤ) := by
      have : 0 < j * p + i := by omega
      exact_mod_cast this
    have hk1 : ((j * p + i : ℕ) : ℤ) < (span P.cells : ℤ) := by
      rw [← hd]; exact_mod_cast lt_of_lt_of_le hjM hMd
    have hmod : (j * p + i) % p = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi1]
    have hnot : ((i : ℕ) : ℤ) ∉ HX := fun h => by
      have := hslotX i h hi1; omega
    have hX : Xw P.cells (((j * p + i : ℕ)) : ℤ) = 1 := by
      have := hperX (j * p + i) (by omega) hjM (by rw [hmod]; omega) (by rw [hmod]; exact hnot)
      rw [this, hmod]; exact hiX
    obtain ⟨i', hi'⟩ := (original_profile_proper_flag_words P hk0 hk1).1.mpr hX
    refine ⟨i', ?_⟩
    have := hrows i'
    have hi'' : P.xi i'.succ = (((j * p + i : ℕ)) : ℤ) := hi'
    rw [hi''] at this
    exact_mod_cast this


/-- **`profile_hprefix` from periodic words.**  For the profile `Q` of a window (link, cap, or any
embedded profile) whose closed words are periodic through `M` periods off the variable slots, with
the slots reading `(0, 1)` initially, the coframe is `γ ⋆ a` below `M p` with `a` grid supported, with
the retained rows and columns read off the words rather than assumed. -/
theorem profile_hprefix_of_periodic_words {X : CornerGluing.Diagram}
    {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX) {n : ℕ}
    (Q : CornerGluing.Profile n) (B : Matrix (Fin n) (Fin n) (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c ((Q.topVar : ℕ) + 1)).submatrix
      ((Fin.succEmb n).trans (residueProbeRows Q)) (Fin.castSuccEmb.trans (residueProbeCols Q)) * B = 1)
    (h0cols : (0 : Fin ((Q.topVar : ℕ) + 1)) ∉ Set.range (Fin.castSuccEmb.trans (residueProbeCols Q)))
    {p M : ℕ} (hp : 0 < p) (hM : 0 < M) (hMp : M * p ≤ (Q.topVar : ℕ))
    (HX HY : Set ℤ)
    (hslotX : ∀ r : ℕ, (r : ℤ) ∈ HX → r < p → Xw Q.cells (r : ℤ) = 0)
    (hslotY : ∀ r : ℕ, (r : ℤ) ∈ HY → r < p → Yw Q.cells (r : ℤ) = 1)
    (hperX : ∀ k : ℕ, 0 < k → k < M * p → 0 < k % p → ((k % p : ℕ) : ℤ) ∉ HX →
      Xw Q.cells (k : ℤ) = Xw Q.cells ((k % p : ℕ) : ℤ))
    (hperY : ∀ k : ℕ, 0 < k → k < M * p → 0 < k % p → ((k % p : ℕ) : ℤ) ∉ HY →
      Yw Q.cells (k : ℤ) = Yw Q.cells ((k % p : ℕ) : ℤ))
    (hA : PeriodicModule.Invertible'
      ((Finset.range p).filter fun i : ℕ => 1 ≤ i ∧ Xw Q.cells (i : ℤ) = 1)
      ((Finset.range p).filter fun i : ℕ => 1 ≤ i ∧ Yw Q.cells (i : ℤ) = 1)
      (residuePhysicalLetters c))
    {g₀ : ℕ → OtherField c.top}
    (hg₀ : PeriodicModule.IsSolution p
      ((Finset.range p).filter fun i : ℕ => 1 ≤ i ∧ Xw Q.cells (i : ℤ) = 1)
      ((Finset.range p).filter fun i : ℕ => 1 ≤ i ∧ Yw Q.cells (i : ℤ) = 1)
      (residuePhysicalLetters c) M g₀) (h0 : g₀ 0 = 1) :
    let g := columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb n).trans (residueProbeRows Q))
        (Fin.castSuccEmb.trans (residueProbeCols Q)) B)
      (Shields.toeplitzLower (residuePhysicalLetters c) ((Q.topVar : ℕ) + 1))
      (Pi.single 0 1))
    ∃ a : ℕ → OtherField c.top, a 0 = 1 ∧ NativeGridSupported p a ∧
      ∀ k, k < M * p → g k = Shields.convCoeff g₀ a k := by
  have hrows : ∀ i : Fin n, ((((Fin.succEmb n).trans (residueProbeRows Q)) i).val : ℤ) =
      Q.xi i.succ := fun i => Int.toNat_of_nonneg (Q.xi_pos _).le
  have hcols : ∀ i : Fin n, ((((Fin.castSuccEmb).trans (residueProbeCols Q)) i).val : ℤ) =
      Q.zeta i.castSucc := fun i => Int.toNat_of_nonneg (Q.zeta_nonneg _)
  have hd : (((Q.topVar : ℕ) : ℕ) : ℤ) = (span Q.cells : ℤ) := by
    change _ = (CornerGluing.span Q.cells : ℤ)
    rw [Q.span_cells_eq_topVar]
  obtain ⟨hcol, hrow⟩ := retained_flags_of_periodic_words hp Q hd hMp HX HY hslotX hslotY
    hperX hperY ((Fin.succEmb n).trans (residueProbeRows Q))
    (Fin.castSuccEmb.trans (residueProbeCols Q)) hrows hcols
  exact profile_hprefix c Q B hAB h0cols hp
    (fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    (fun c' hc => ⟨(Finset.mem_filter.mp hc).2.1, Finset.mem_range.mp (Finset.mem_filter.mp hc).1⟩)
    hM (by omega) hA hcol hrow hg₀ h0


section Sweep

/-- The closed words of `D` are periodic through `M` periods off the slot sets `HX`, `HY`. -/
def WordsPeriodicThrough (D : CornerGluing.Diagram) (p : ℕ) (HX HY : Set ℤ) (M : ℕ) : Prop :=
  (∀ k : ℕ, 0 < k → k < M * p → 0 < k % p → ((k % p : ℕ) : ℤ) ∉ HX →
      Xw D (k : ℤ) = Xw D ((k % p : ℕ) : ℤ)) ∧
  (∀ k : ℕ, 0 < k → k < M * p → 0 < k % p → ((k % p : ℕ) : ℤ) ∉ HY →
      Yw D (k : ℤ) = Yw D ((k % p : ℕ) : ℤ))

theorem WordsPeriodicThrough.mono {D : CornerGluing.Diagram} {p : ℕ} {HX HY : Set ℤ} {M M' : ℕ}
    (h : WordsPeriodicThrough D p HX HY M) (hM : M' ≤ M) :
    WordsPeriodicThrough D p HX HY M' :=
  ⟨fun k hk hkM => h.1 k hk (lt_of_lt_of_le hkM (Nat.mul_le_mul_right p hM)),
   fun k hk hkM => h.2 k hk (lt_of_lt_of_le hkM (Nat.mul_le_mul_right p hM))⟩

/-- Through zero periods there is nothing to say. -/
theorem wordsPeriodicThrough_zero (D : CornerGluing.Diagram) (p : ℕ) (HX HY : Set ℤ) :
    WordsPeriodicThrough D p HX HY 0 :=
  ⟨fun _ _ hk => absurd hk (by simp), fun _ _ hk => absurd hk (by simp)⟩

/-- **The sweep.**  The period-by-period induction that carries the known region.  The base case is
the first window (periodicity through one period is vacuous: every position below `p` is its own
residue), and each step is the return of the words of the next period from the run energy over the
periods already returned.  The conclusion carries no known-region binder: the step is the only
input. -/
theorem words_periodic_of_steps (D : CornerGluing.Diagram) (p : ℕ) (HX HY : Set ℤ)
    (Mmax : ℕ)
    (step : ∀ M, 1 ≤ M → M < Mmax → WordsPeriodicThrough D p HX HY M →
      WordsPeriodicThrough D p HX HY (M + 1)) :
    WordsPeriodicThrough D p HX HY Mmax := by
  have base : WordsPeriodicThrough D p HX HY 1 := by
    refine ⟨fun k hk hkM hr _ => ?_, fun k hk hkM hr _ => ?_⟩
    · have : k % p = k := Nat.mod_eq_of_lt (by omega)
      rw [this]
    · have : k % p = k := Nat.mod_eq_of_lt (by omega)
      rw [this]
  rcases Nat.eq_zero_or_pos Mmax with h0 | hpos
  · subst h0; exact wordsPeriodicThrough_zero D p HX HY
  have key : ∀ M, 1 ≤ M → M ≤ Mmax → WordsPeriodicThrough D p HX HY M := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => intro _; exact base
    | succ M hM ih =>
      intro hle
      exact step M hM (by omega) (ih (by omega))
  exact key Mmax hpos le_rfl

end Sweep

end SkewRestorationBash
