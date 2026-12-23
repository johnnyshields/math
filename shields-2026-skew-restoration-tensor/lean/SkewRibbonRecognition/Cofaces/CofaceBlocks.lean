-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CofaceBlocks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CofaceBlocks.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CofaceBlocks.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CofaceData

/-!
# The block containing a proper column

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`): blocks of the proper corner.

A cut at `c` is a closed block boundary of the proper matrix: every row from index `c` on ends
below every column before `c`.  Index `0` is always a cut, so every column lies in a block that
starts at a cut with no cut between that start and the column.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing
open scoped Matrix

variable {n m : ℕ}

/-- A closed block boundary at `c`: the rows from `c` on ends below the columns before `c`. -/
def IsCut (ξ ζ : Fin n → ℤ) (c : ℕ) : Prop :=
  ∀ i j : Fin n, j.val < c → c ≤ i.val → ξ i < ζ j

theorem isCut_zero (ξ ζ : Fin n → ℤ) : IsCut ξ ζ 0 := fun _ j hj _ => absurd hj (by omega)

/-- The start of the block containing column `jk`: a cut `c ≤ jk` with no cut in `(c, jk]`, so
that `ζ_j ≤ ξ_{j+1}` for `c ≤ j < jk`. -/
theorem exists_block_start {ξ ζ : Fin n → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (jk : Fin n) :
    ∃ c : ℕ, c ≤ jk.val ∧ IsCut ξ ζ c ∧
      ∀ j : Fin n, c ≤ j.val → ∀ hj : j.val + 1 < n, j.val < jk.val →
        ζ j ≤ ξ ⟨j.val + 1, hj⟩ := by
  classical
  set c := Nat.findGreatest (fun c => IsCut ξ ζ c) jk.val with hc
  have hc0 : IsCut ξ ζ c := Nat.findGreatest_spec (P := fun c => IsCut ξ ζ c) (Nat.zero_le _)
    (isCut_zero ξ ζ)
  refine ⟨c, Nat.findGreatest_le _, hc0, ?_⟩
  intro j hcj hj hjk
  by_contra hlt
  push Not at hlt
  have hcut : IsCut ξ ζ (j.val + 1) := by
    intro i j' hj' hi
    have h1 : ξ i ≤ ξ ⟨j.val + 1, hj⟩ := hξ.antitone (Fin.le_def.mpr hi)
    have h2 : ζ j ≤ ζ j' := hζ.antitone (Fin.le_def.mpr (by omega))
    omega
  have := Nat.le_findGreatest (P := fun c => IsCut ξ ζ c) (show j.val + 1 ≤ jk.val by omega) hcut
  omega

theorem isCut_succ_of_lt {ξ ζ : Fin n → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (j : Fin n) (hj : j.val + 1 < n) (h : ξ ⟨j.val + 1, hj⟩ < ζ j) : IsCut ξ ζ (j.val + 1) := by
  intro i j' hj' hi
  have h1 : ξ i ≤ ξ ⟨j.val + 1, hj⟩ := hξ.antitone (Fin.le_def.mpr hi)
  have h2 : ζ j ≤ ζ j' := hζ.antitone (Fin.le_def.mpr (by omega))
  omega

/-- The block structure at an insertion value `a`: a cut `c`, the number `q` of columns above
`a` and the number `t` of rows above `a`, with the conditions that make the bordered board
connected. -/
theorem exists_insertion_block {ξ ζ : Fin n → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hle : ∀ i, ζ i ≤ ξ i) (a : ℤ) (hne : ∀ i, ξ i ≠ a) :
    ∃ c t : ℕ, c ≤ t ∧ t ≤ n ∧ IsCut ξ ζ c ∧ (∀ j : Fin n, j.val < c → a < ζ j) ∧
      (∀ i : Fin n, i.val < t ↔ a < ξ i) ∧
      (∀ j : Fin n, c ≤ j.val → j.val + 1 = t → ζ j ≤ a) ∧
      (∀ j : Fin n, ∀ hj : j.val + 1 < n, c ≤ j.val → j.val + 1 < t → ζ j ≤ ξ ⟨j.val + 1, hj⟩) := by
  classical
  -- q: number of columns above a
  set q := Nat.findGreatest (fun t => ∀ j : Fin n, j.val < t → a < ζ j) n with hq
  have hqn : q ≤ n := Nat.findGreatest_le _
  have hq1 : ∀ j : Fin n, j.val < q → a < ζ j :=
    Nat.findGreatest_spec (P := fun t => ∀ j : Fin n, j.val < t → a < ζ j) (Nat.zero_le _)
      (fun j hj => absurd hj (by omega))
  have hq2 : ∀ j : Fin n, q ≤ j.val → ζ j ≤ a := by
    intro j hj
    by_contra hlt
    push Not at hlt
    have hall : ∀ j' : Fin n, j'.val < j.val + 1 → a < ζ j' := by
      intro j' hj'
      have : ζ j ≤ ζ j' := hζ.antitone (Fin.le_def.mpr (by omega))
      omega
    have := Nat.le_findGreatest (P := fun t => ∀ j : Fin n, j.val < t → a < ζ j)
      (show j.val + 1 ≤ n by have := j.isLt; omega) hall
    omega
  -- t: number of rows above a
  set t := Nat.findGreatest (fun t => ∀ i : Fin n, i.val < t → a < ξ i) n with ht
  have htn : t ≤ n := Nat.findGreatest_le _
  have ht1 : ∀ i : Fin n, i.val < t → a < ξ i :=
    Nat.findGreatest_spec (P := fun t => ∀ i : Fin n, i.val < t → a < ξ i) (Nat.zero_le _)
      (fun j hj => absurd hj (by omega))
  have ht2 : ∀ i : Fin n, t ≤ i.val → ξ i < a := by
    intro i hi
    by_contra hlt
    push Not at hlt
    have hlt' : a < ξ i := lt_of_le_of_ne hlt (hne i).symm
    have hall : ∀ i' : Fin n, i'.val < i.val + 1 → a < ξ i' := by
      intro i' hi'
      have : ξ i ≤ ξ i' := hξ.antitone (Fin.le_def.mpr (by omega))
      omega
    have := Nat.le_findGreatest (P := fun t => ∀ i : Fin n, i.val < t → a < ξ i)
      (show i.val + 1 ≤ n by have := i.isLt; omega) hall
    omega
  have hqt : q ≤ t := by
    refine Nat.le_findGreatest hqn fun i hi => ?_
    exact (hq1 i hi).trans_le ((hle i)) |>.trans_le le_rfl |> fun h => lt_of_lt_of_le (hq1 i hi) (hle i)
  -- c: the largest cut at most q
  set c := Nat.findGreatest (fun c => IsCut ξ ζ c) q with hc
  have hcq : c ≤ q := Nat.findGreatest_le _
  have hc0 : IsCut ξ ζ c := Nat.findGreatest_spec (P := fun c => IsCut ξ ζ c) (Nat.zero_le _)
    (isCut_zero ξ ζ)
  have hcmax : ∀ s, c < s → s ≤ q → ¬ IsCut ξ ζ s := fun s hs hsq hcs => by
    have := Nat.le_findGreatest (P := fun c => IsCut ξ ζ c) hsq hcs
    omega
  refine ⟨c, t, hcq.trans hqt, htn, hc0, fun j hj => hq1 j (by omega), fun i => ⟨fun h => ht1 i h, fun h => ?_⟩, ?_, ?_⟩
  · by_contra hge
    exact absurd (ht2 i (by omega)) (not_lt.mpr h.le)
  · intro j hcj hjt
    by_contra hlt
    push Not at hlt
    have hjq : j.val < q := by
      by_contra hge
      exact absurd (hq2 j (by omega)) (not_le.mpr hlt)
    -- t = j+1 ≤ q, so t = q
    have htq : t = q := by omega
    have hcut : IsCut ξ ζ q := by
      intro i j' hj' hi
      have hxi : ξ i < a := ht2 i (by omega)
      have := hq1 j' hj'
      omega
    have := hcmax q (by omega) le_rfl
    exact this hcut
  · intro j hj hcj hjt
    by_cases hjq : j.val + 1 ≤ q
    · by_contra hlt
      push Not at hlt
      exact hcmax (j.val + 1) (by omega) hjq (isCut_succ_of_lt hξ hζ j hj hlt)
    · have h1 : ζ j ≤ a := hq2 j (by omega)
      have h2 : a < ξ ⟨j.val + 1, hj⟩ := ht1 _ (by simpa using hjt)
      omega

/-! ### The coordinates of a profile -/

/-- The rows `ξ_i = X_{i+1}` of the proper matrix of a profile. -/
def properRows (P : Profile n) : Fin n → ℤ := fun i => P.xi i.succ

/-- The columns `ζ_j = Y_j`, `j < n`, of the proper matrix of a profile. -/
def properCols (P : Profile n) : Fin n → ℤ := fun j => P.zeta j.castSucc

/-- The coordinate `G_j = -(T⁻¹ b)_j` of the right coframe at the column `j`. -/
noncomputable def cofaceG (P : Profile n) (j : Fin n) : FractionRing Lambda :=
  -(((jtF (properRows P) (properCols P))⁻¹ *ᵥ zeroCol (properRows P)) j)

theorem properRows_strictAnti (P : Profile n) : StrictAnti (properRows P) :=
  fun _ _ h => P.xi_strictAnti (Fin.succ_lt_succ_iff.mpr h)

theorem properCols_strictAnti (P : Profile n) : StrictAnti (properCols P) :=
  fun _ _ h => P.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr h)

theorem properCols_le_rows (P : Profile n) (i : Fin n) : properCols P i ≤ properRows P i :=
  P.zeta_le_xi_succ i

theorem properCols_pos (P : Profile n) (j : Fin n) : 0 < properCols P j := by
  have := P.zeta_strictAnti (Fin.castSucc_lt_last j)
  have h0 := P.zeta_last
  simp only [properCols]; omega

/-- The contents of the beta cells lie strictly between `0` and the top row label. -/
theorem contents_betaCells_subset {ξ ζ : Fin (m + 1) → ℤ} (hξ : StrictAnti ξ)
    (hζpos : ∀ j, 0 < ζ j) :
    contents (CornerGluing.betaCells ξ ζ) ⊆ Finset.Ico 1 (ξ 0) := by
  intro x hx
  obtain ⟨⟨i, b⟩, hc, rfl⟩ := Finset.mem_image.mp hx
  simp only [CornerGluing.betaCells, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq] at hc
  obtain ⟨i', ⟨b', hb', hib⟩⟩ := hc
  obtain ⟨rfl, rfl⟩ := hib
  have h1 := hζpos i'
  have h2 : ξ i' ≤ ξ 0 := hξ.antitone (Fin.zero_le i')
  simp only [content, Finset.mem_Ico]
  omega

/-- Every component of the beta cells has span below the top row label. -/
theorem span_component_betaCells_lt {ξ ζ : Fin (m + 1) → ℤ} (hξ : StrictAnti ξ)
    (hζpos : ∀ j, 0 < ζ j) (hle : ∀ j, ζ j ≤ ξ j) {C : Diagram}
    (hC : C ∈ edgeComponents (CornerGluing.betaCells ξ ζ)) : (span C : ℤ) < ξ 0 := by
  have hsub : contents C ⊆ Finset.Ico 1 (ξ 0) := by
    refine Finset.Subset.trans ?_ (contents_betaCells_subset hξ hζpos)
    exact Finset.image_subset_image (component_subset hC)
  have := Finset.card_le_card hsub
  rw [Int.card_Ico] at this
  have hpos : 0 < ξ 0 := by
    have := hζpos 0; have := hle 0; omega
  unfold span
  omega

/-- The beta cells of strictly decreasing lists with nonnegative columns form a skew diagram. -/
theorem isSkew_betaCells {ξ ζ : Fin (m + 1) → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hz : ∀ i, 0 ≤ ζ i) : IsSkew (CornerGluing.betaCells ξ ζ) := by
  rw [CornerGluing.betaCells_eq_skewDiagram hξ hζ hz]
  exact CornerGluing.isSkew_skewDiagram _ _

theorem card_cells_int {n : ℕ} (P : Profile n) :
    (P.cells.card : ℤ) = ∑ i, (P.xi i - P.zeta i) := by
  rw [Profile.card_cells]
  push_cast
  exact Finset.sum_congr rfl fun i _ => (P.xi_sub_zeta i).symm

theorem sum_dropAppendZero (ζ' : Fin (m + 1) → ℤ) (k : Fin (m + 1)) :
    ∑ j, dropAppendZero ζ' k j = ∑ j, ζ' j - ζ' k := by
  rw [Fin.sum_univ_castSucc]
  have h1 : ∀ j : Fin m, dropAppendZero ζ' k j.castSucc = ζ' (k.succAbove j) := by
    intro j; simp [dropAppendZero]
  have h2 : dropAppendZero ζ' k (Fin.last m) = 0 := by simp [dropAppendZero]
  rw [h2, add_zero, Finset.sum_congr rfl fun j _ => h1 j]
  have := Fin.sum_univ_succAbove ζ' k
  omega

/-- The profile area exceeds the numerator's: `N + ∑_{i<c}(ξ_i - ζ_i) - ζ_k > 0`. -/
theorem card_numerator_lt {c m : ℕ} (P : Profile (c + (m + 1))) (S : Profile m) (k : Fin (m + 1))
    (hSx : S.xi = fun i => properRows P (Fin.natAdd c i))
    (hSz : S.zeta = dropAppendZero (fun j => properCols P (Fin.natAdd c j)) k) :
    S.cells.card < P.cells.card := by
  have hP := card_cells_int P
  have hS := card_cells_int S
  have hP2 : (P.cells.card : ℤ) = P.xi 0 + ∑ i : Fin (c + (m + 1)), properRows P i -
      ∑ i : Fin (c + (m + 1)), properCols P i := by
    have := Fin.sum_univ_succ (fun i => P.xi i) (n := c + (m + 1))
    have h2 := Fin.sum_univ_castSucc (fun i => P.zeta i) (n := c + (m + 1))
    simp only [properRows, properCols]
    rw [P.zeta_last] at h2
    rw [card_cells_int, Finset.sum_sub_distrib]
    omega
  rw [Fin.sum_univ_add (fun i => properRows P i), Fin.sum_univ_add (fun i => properCols P i)] at hP2
  rw [Finset.sum_sub_distrib, hSx, hSz, sum_dropAppendZero] at hS
  beta_reduce at hS
  have hk := properCols_le_rows P (Fin.natAdd c k)
  have hN : properRows P (Fin.natAdd c k) < P.xi 0 :=
    P.xi_strictAnti (Fin.succ_pos _)
  have hnn : 0 ≤ ∑ i : Fin c, (properRows P (Fin.castAdd (m + 1) i) -
      properCols P (Fin.castAdd (m + 1) i)) :=
    Finset.sum_nonneg fun i _ => by have := properCols_le_rows P (Fin.castAdd (m + 1) i); omega
  rw [Finset.sum_sub_distrib] at hnn
  have : (S.cells.card : ℤ) < P.cells.card := by omega
  exact_mod_cast this

/-- **`ph:coface-data`, the coordinates `G_k`.**  For a proper column `jk` of a profile there are
an actual connected diagram `S` and the diagram `D` of the lower blocks such that
`G_k = (-1)^{n - jk}` times the function of `S` over the function of `D`, `S` has strictly smaller
area than the profile's diagram, and every component of `D` has smaller span than `S`. -/
theorem coface_G_actual (P : Profile n) (jk : Fin n) :
    ∃ (m : ℕ) (S : Profile m) (D : Diagram), IsConnectedSkew S.cells ∧
      S.cells.card < P.cells.card ∧ (∀ C ∈ edgeComponents D, span C < span S.cells) ∧ IsSkew D ∧
      cofaceG P jk = (-1) ^ (n - jk.val) * algebraMap Lambda (FractionRing Lambda)
        (cellSchur S.cells) / algebraMap Lambda (FractionRing Lambda) (cellSchur D) := by
  obtain ⟨c, hcjk, hcut, hin⟩ := exists_block_start (properRows_strictAnti P)
    (properCols_strictAnti P) jk
  have hjk := jk.isLt
  obtain ⟨m, rfl⟩ : ∃ m, n = c + (m + 1) := ⟨n - c - 1, by omega⟩
  set k : Fin (m + 1) := ⟨jk.val - c, by omega⟩ with hk
  have hjkk : Fin.natAdd c k = jk := Fin.ext (by simp [hk]; omega)
  obtain ⟨S, hS, hSx, hSz, hG⟩ := coface_G (ξ := properRows P) (ζ := properCols P)
    (properRows_strictAnti P) (properCols_strictAnti P) (properCols_le_rows P)
    (properCols_pos P) (P.xi_pos _)
    (fun i j => hcut _ _ (by simp) (by simp)) k (fun j hj => by
      have hj' := Fin.lt_def.mp hj
      simp only [hk, Fin.val_castSucc] at hj'
      have := hin (Fin.natAdd c j.castSucc) (by simp) (by simp; omega) (by simp; omega)
      have e : (⟨(Fin.natAdd c j.castSucc).val + 1, by simp; omega⟩ : Fin (c + (m + 1))) =
          Fin.natAdd c j.succ := Fin.ext (by simp; omega)
      simpa only [e] using this)
  refine ⟨m, S, CornerGluing.betaCells (fun i => properRows P (Fin.natAdd c i))
    fun j => properCols P (Fin.natAdd c j), hS, card_numerator_lt P S k hSx hSz, ?_, ?_, ?_⟩
  · intro C hC
    have h1 := span_component_betaCells_lt (ξ := fun i => properRows P (Fin.natAdd c i))
      (ζ := fun j => properCols P (Fin.natAdd c j))
      (fun i j hij => properRows_strictAnti P (by
        have := Fin.lt_def.mp hij; exact Fin.lt_def.mpr (by rw [Fin.val_natAdd, Fin.val_natAdd]; omega)))
      (fun j => properCols_pos P _) (fun j => properCols_le_rows P _) hC
    have h2 := Profile.span_cells S
    rw [hSx] at h2
    have : (span C : ℤ) < span S.cells := by rw [h2]; exact h1
    exact_mod_cast this
  · have hlt : ∀ (i j : Fin (m + 1)), i < j → Fin.natAdd c i < Fin.natAdd c j := fun i j hij =>
      Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
    exact isSkew_betaCells (fun i j hij => properRows_strictAnti P (hlt i j hij))
      (fun i j hij => properCols_strictAnti P (hlt i j hij)) fun j => (properCols_pos P _).le
  · have he : c + (m + 1) - jk.val = m + 1 - k.val := by simp [hk]; omega
    rw [cofaceG, he]
    rw [hjkk] at hG
    exact hG

end SkewRibbonRecognition
