-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/TwoWindowMixed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/TwoWindowMixed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/TwoWindowMixed.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.TwoWindow
import SkewRibbonRecognition.Boundary.ZeroPortMixed
import SkewGluing.OrdinaryDrift

/-!
# The two-window construction, mixed roots

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Zero-row comparisons and two-window
sewing" (`sec:boundary`, `ge:two-window`, the mixed assertions and `ge:eq:strict-loss`).

* `closedHeight_lt`, `closedHeight_span`: a connected diagram has positive closed heights before
  its span and height zero at its span.
* `block_sum_shift`: sums of an `f`-periodic word over `f` consecutive positions do not depend on
  the start.
* `carried_c_excluded`: carried type-(c) children admit neither a complete positive window
  (`ge:eq:positive-window`) nor, under the column inequality `ge:eq:column-inequality`, a complete
  negative one, the latter by the strict loss `ge:eq:strict-loss`.
* `fold_residues`: the single fold on the residues; the row word is constant on the classes modulo
  `d = gcd(f, b, c)`, and the column word on every class foreign to both projected ports.
* `two_window_mixed`: the mixed assertions; crossed orientations and carried type (c) are excluded,
  and the full type-(d) fold of `K` (or `K` itself when `d = f`) is put on both children by the
  aligned finish and on `P` by the decoder.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

/-! ### Closed heights -/

theorem closedHeight_eq_heightWord {P : Diagram} {k : ℕ} (hk : k < span P) :
    closedHeight P k = heightWord (fun i : ℕ => wordA P i) (fun i : ℕ => wordB P i) k := by
  induction k with
  | zero => simp [closedHeight, heightWord, closedX_zero, closedY_zero]
  | succ k ih =>
    rw [closedHeight, sum_range_succ, ← closedHeight, ih (by omega), heightWord,
      heightWord, sum_range_succ, closedY_interior (by omega) hk, closedX_interior (by omega) hk]
    push_cast; ring

theorem closedHeight_succ (P : Diagram) (k : ℕ) :
    closedHeight P (k + 1) = closedHeight P k + (closedY P (k + 1) - closedX P (k + 1)) := by
  unfold closedHeight; rw [sum_range_succ]

/-- A connected diagram has positive closed heights before its span. -/
theorem closedHeight_lt {P : Diagram} (hP : IsConnectedSkew P) {k : ℕ} (hk : k < span P) :
    0 < closedHeight P k := by
  rw [closedHeight_eq_heightWord hk]
  exact (ordFold_wordData_wA_wB hP).pos k hk

/-- A connected diagram has closed height zero at its span. -/
theorem closedHeight_span {P : Diagram} (hP : IsConnectedSkew P) :
    closedHeight P (span P) = 0 := by
  have hN : 1 ≤ span P := by have := span_pos hP; omega
  obtain ⟨n, hn⟩ : ∃ n, span P = n + 1 := ⟨span P - 1, by omega⟩
  rw [hn, closedHeight, sum_range_succ, ← closedHeight, closedHeight_eq_heightWord (by omega),
    ← hn, closedY_span (by omega), closedX_span (by omega)]
  have := (ordFold_wordData_wA_wB hP).last
  rw [show span P - 1 = n by omega] at this
  change heightWord (fun i : ℕ => wordA P i) (fun i : ℕ => wordB P i) n = 1 at this
  rw [this]; ring

/-! ### Periodic block sums -/

/-- Sums of an `f`-periodic word over `f` consecutive positions do not depend on the start. -/
theorem block_sum_shift {f : ℕ} (hf : 0 < f) (G : ℕ → ℤ) (y₀ : ℕ) :
    ∑ i ∈ range f, G ((y₀ + i) % f) = ∑ i ∈ range f, G i := by
  have := sum_shift_eq hf (u := y₀) (F := fun i => G ((y₀ + i) % f)) (G := G)
    (fun r _ => by rw [Nat.add_comm])
  exact this.symm

/-- A word of nonnegative increments `F(y + u) - F(y)` along an `f`-periodic `F`, over a complete
block, has zero increments throughout the block. -/
theorem block_zero {f u : ℕ} (hf : 0 < f) (G : ℕ → ℤ) {y₀ : ℕ}
    (hle : ∀ i < f, G ((y₀ + i) % f) ≤ G ((y₀ + i + u) % f)) :
    ∀ i < f, G ((y₀ + i + u) % f) = G ((y₀ + i) % f) := by
  have h1 := block_sum_shift hf G y₀
  have h2 := block_sum_shift hf G (y₀ + u)
  have hsum : ∑ i ∈ range f, (G ((y₀ + i + u) % f) - G ((y₀ + i) % f)) = 0 := by
    rw [sum_sub_distrib, h1]
    rw [show ∑ i ∈ range f, G ((y₀ + i + u) % f) = ∑ i ∈ range f, G ((y₀ + u + i) % f) from
      sum_congr rfl fun i _ => by rw [Nat.add_right_comm], h2, sub_self]
  have hnn : ∀ i ∈ range f, 0 ≤ G ((y₀ + i + u) % f) - G ((y₀ + i) % f) :=
    fun i hi => by have := hle i (mem_range.1 hi); linarith
  have := (sum_eq_zero_iff_of_nonneg hnn).1 hsum
  intro i hi
  have := this i (mem_range.2 hi)
  linarith

/-- Every position of a window of length at least `f` lies in a complete block inside it. -/
theorem exists_block {f W y : ℕ} (hf : 0 < f) (hW : f - 1 ≤ W) (hy : y ≤ W) :
    ∃ y₀ i, i < f ∧ y = y₀ + i ∧ y₀ + f - 1 ≤ W :=
  ⟨min y (W + 1 - f), y - min y (W + 1 - f), by omega, by omega, by omega⟩

/-! ### Carried type (c) -/

/-- The closed column word of a parent of a type-(c) mark is the reversed native row word of the
rotated type-(d) mark. -/
theorem closedY_rotate {P : Diagram} (hP : IsConnectedSkew P) (hpos : 0 < span P) {y : ℕ}
    (hy : y ≤ span P) : closedY (SkewGluing.rotate P) y = closedX P (span P - y) := by
  unfold closedX closedY
  rw [span_rotate]
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp [hpos.ne']
  rcases Nat.eq_or_lt_of_le hy with rfl | hyN
  · simp [hpos.ne']
  rw [ite_eq_right hy0.ne', ite_eq_right hyN.ne, ite_eq_right (by omega),
    ite_eq_right (by omega), wordA_rotate hP]
  congr 1; push_cast [hy]; ring

/-- On a carried type-(c) chart, the closed column word is `y ↦ G((N - y) mod f)` for the native
row word `G` of the rotated mark. -/
theorem closedY_case_c {K : MarkedInner} {D F : Diagram} (hχ : (Chart.mk D K).IsProperLegal)
    (hF : (Chart.mk D K).IsChartOf F) (hcc : K.case = .c) :
    ∀ y ≤ span F, closedY F y =
      mnB (wordB K.rotate.E) ((span F - y) % K.period.toNat) := by
  have hω := hχ.2.2.2
  have hW : K.W.Nonempty := by
    by_contra hW
    have := (show K.IsLegalEmpty from ⟨hω, Finset.not_nonempty_iff_eq_empty.1 hW⟩).case_a
    rw [hcc] at this; exact absurd this (by decide)
  have hlR : K.rotate.IsLegalNonempty := rotate_isLegalNonempty ⟨hω, hW⟩
  have hRd : K.rotate.case = .d := by simp [hcc, AttachCase.rotate]
  obtain ⟨s, t, hph⟩ := hlR.exists_phases
  have hrD : IsConnectedSkew (SkewGluing.rotate D) := isConnectedSkew_rotate hχ.1
  have hrD2 : 2 ≤ span (SkewGluing.rotate D) := by
    rw [span_rotate]; exact two_le_span_of_two_le_card hχ.1 hχ.2.1
  set Q := K.rotate.compose (SkewGluing.rotate D) with hQ
  have hQc : IsConnectedSkew Q := hlR.1.isConnectedSkew_compose hrD
  have heq : K.compose D = SkewGluing.rotate Q := by
    have := rotate_compose (D := SkewGluing.rotate D) (hχ.1.2.1.image _) K.rotate
    rw [SkewGluing.rotate_rotate, MarkedInner.rotate_rotate] at this
    exact this
  obtain ⟨v, hv⟩ := hF
  change F = SkewGluing.translate v (K.compose D) at hv
  have hsp : span F = span Q := by rw [hv, span_translate, heq, span_rotate]
  have hQpos : 0 < span Q := by have := span_pos hQc; omega
  intro y hy
  have hRc := isConnectedSkew_rotate hQc
  have hyQ : y ≤ span Q := by rw [← hsp]; exact hy
  rw [hsp, hv, heq, closedY_translate hRc v (by rw [span_rotate]; exact hyQ),
    closedY_rotate hQc hQpos hyQ,
    native_row_compose hlR hRd hph hrD hrD2 _ (Nat.sub_le _ _), period_rotate]

/-- **Carried type (c) is excluded** (`ge:two-window`, mixed roots).  Two carried type-(c)
children through one mark admit no complete positive window carrying the two unit edits, and no
complete negative window satisfying the column inequality. -/
theorem carried_c_excluded {P S T : Diagram} {H L D α β : ℕ}
    (hS : IsConnectedSkew S) (hT : IsConnectedSkew T)
    (hNS : span S = H) (hNT : span T = H) (hD : 0 < D) (hDH : D < H)
    (hα : L ≤ α ∧ α ≤ H) (hβ : L ≤ β ∧ β ≤ H) (hαβ : α ≠ β)
    (cutYS : ∀ x ≤ H, closedY S x = closedY P x - if x = β then 1 else 0)
    (cutYT : ∀ x ≤ H, closedY T x = closedY P (x + L) + if x + L = α then 1 else 0)
    (hneg : ∀ x ≤ H - D, closedX T (x + D) = closedX S x)
    (hcol : ∀ x ≤ H - D, closedY T (x + D) ≤ closedY S x)
    {K : MarkedInner} {DS DT : Diagram}
    (hχS : (Chart.mk DS K).IsProperLegal) (hSc : (Chart.mk DS K).IsChartOf S)
    (hχT : (Chart.mk DT K).IsProperLegal) (hTc : (Chart.mk DT K).IsChartOf T)
    (hcc : K.case = .c) (hf : 0 < K.period.toNat)
    (hcov : K.period.toNat - 1 ≤ H - L ∨ K.period.toNat - 1 ≤ H - D) : False := by
  have eS := closedY_case_c hχS hSc hcc
  have eT := closedY_case_c hχT hTc hcc
  rw [hNS] at eS
  rw [hNT] at eT
  set f := K.period.toNat with hfdef
  set G := mnB (wordB K.rotate.E) with hG
  rcases hcov with hcov | hcov
  · -- the complete positive window: `G(y + L) - G(y) = [H - y = α] + [H - y = β]`
    have hLH : L ≤ H := le_trans hα.1 hα.2
    have hinc : ∀ y ≤ H - L, G ((y + L) % f) - G (y % f) =
        (if H - y = α then 1 else 0) + (if H - y = β then 1 else 0) := by
      intro y hy
      have e1 := cutYT (H - L - y) (by omega)
      have e2 := cutYS (H - y) (by omega)
      rw [eT _ (by omega), show H - (H - L - y) = y + L by omega,
        show H - L - y + L = H - y by omega] at e1
      rw [eS _ (by omega), show H - (H - y) = y by omega] at e2
      rw [e1, e2]
      by_cases h : H - y = α
      · rw [ite_eq_left h, ite_eq_right (fun e => hαβ (h.symm.trans e))]; ring
      · rw [ite_eq_right h]; ring
    obtain ⟨y₀, i, hi, hyi, hblk⟩ := exists_block hf hcov (y := H - α) (by omega)
    have hz := block_zero (u := L) hf G (y₀ := y₀) (fun j hj => by
      have := hinc (y₀ + j) (by omega)
      have h0 : (0 : ℤ) ≤ (if H - (y₀ + j) = α then 1 else 0) +
          (if H - (y₀ + j) = β then 1 else 0) := by split_ifs <;> norm_num
      linarith) i hi
    have := hinc (y₀ + i) (by omega)
    rw [hz, sub_self, ← hyi, show H - (H - α) = α by omega, ite_eq_left rfl,
      ite_eq_right hαβ] at this
    norm_num at this
  · -- the complete negative window: the column inequality is an equality, then the strict loss
    have hinc : ∀ y ≤ H - D, G (y % f) ≤ G ((y + D) % f) := by
      intro y hy
      have := hcol (H - D - y) (by omega)
      rw [eT _ (by omega), eS _ (by omega), show H - (H - D - y + D) = y by omega,
        show H - (H - D - y) = y + D by omega] at this
      exact this
    have heqY : ∀ x ≤ H - D, closedY T (x + D) = closedY S x := by
      intro x hx
      obtain ⟨y₀, i, hi, hyi, hblk⟩ := exists_block hf hcov (y := H - D - x) (by omega)
      have hz := block_zero (u := D) hf G (y₀ := y₀)
        (fun j hj => hinc (y₀ + j) (by omega)) i hi
      rw [eT _ (by omega), eS _ (by omega), show H - (x + D) = y₀ + i by omega,
        show H - x = y₀ + i + D by omega, hz]
    -- the strict loss
    have hsum : ∀ k ≤ H - D, closedHeight T (k + D) - closedHeight T (D - 1) =
        closedHeight S k := by
      intro k
      induction k with
      | zero =>
        intro _
        have e1 := closedHeight_succ T (D - 1)
        rw [show D - 1 + 1 = 0 + D by omega] at e1
        have e2 : closedHeight S 0 = closedY S 0 - closedX S 0 := by simp [closedHeight]
        rw [e1, e2, heqY 0 (by omega), hneg 0 (by omega)]
        ring
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have e1 := closedHeight_succ T (k + D)
        have e2 := closedHeight_succ S k
        rw [show k + D + 1 = (k + 1) + D by omega] at e1
        rw [e1, e2, heqY (k + 1) hk, hneg (k + 1) hk]
        linarith
    have h1 := hsum (H - D) le_rfl
    have hT0 := closedHeight_span hT
    rw [hNT] at hT0
    rw [show H - D + D = H by omega, hT0] at h1
    have h2 := closedHeight_lt hT (k := D - 1) (by omega)
    have h3 := closedHeight_lt hS (k := H - D) (by omega)
    linarith

/-! ### The single fold on the residues -/

/-- **Two observed nonincreasing shifts.**  A word of period `f`, nonincreasing along `b` everywhere
and along `c` from every start in `[0, gcd f b)`, is periodic of period `gcd (gcd f b) c`. -/
theorem two_shift_antitone {f b c : ℕ} (hf : 0 < f) {R : ℤ → ℤ} (hR : Function.Periodic R f)
    (hb : ∀ z, R (z + b) ≤ R z)
    (hc : ∀ z : ℤ, 0 ≤ z → z < (Nat.gcd f b : ℤ) → R (z + c) ≤ R z) :
    Function.Periodic R (Nat.gcd (Nat.gcd f b) c) := by
  have hbp := periodic_of_antitone_cycle hf hR hb
  have he := periodic_gcd hR hbp
  set e := Nat.gcd f b with hedef
  have he0 : 0 < e := Nat.gcd_pos_of_pos_left b hf
  have hcall : ∀ z, R (z + c) ≤ R z := by
    intro z
    have hd := Int.emod_add_mul_ediv z e
    have h0 : 0 ≤ z % (e : ℤ) := Int.emod_nonneg _ (by exact_mod_cast he0.ne')
    have h1 : z % (e : ℤ) < e := Int.emod_lt_of_pos _ (by exact_mod_cast he0)
    have k1 := he.int_mul (z / (e : ℤ)) (z % (e : ℤ) + c)
    have k2 := he.int_mul (z / (e : ℤ)) (z % (e : ℤ))
    simp only [Int.cast_id] at k1 k2
    rw [show z % (e : ℤ) + c + z / (e : ℤ) * e = z + c by linarith] at k1
    rw [show z % (e : ℤ) + z / (e : ℤ) * e = z by linarith] at k2
    calc R (z + c) = R (z % (e : ℤ) + c) := k1
      _ ≤ R (z % (e : ℤ)) := hc _ h0 h1
      _ = R z := k2.symm
  exact periodic_gcd he (periodic_of_antitone_cycle hf hR hcall)

theorem emod_toNat_mod {f d : ℕ} (hd : d ∣ f) (hf : 0 < f) (z : ℤ) :
    (z % (f : ℤ)).toNat % d = (z % (d : ℤ)).toNat := by
  have h0 : 0 ≤ z % (f : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hf.ne')
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hf
  have h1 : 0 ≤ z % (d : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hd0.ne')
  have : ((((z % (f : ℤ)).toNat % d : ℕ)) : ℤ) = (((z % (d : ℤ)).toNat : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1,
      Int.emod_emod_of_dvd _ (by exact_mod_cast hd)]
  exact_mod_cast this

/-- **The single fold on the residues** (`ge:two-window`).  Let `b`, `c` be the two shifts, with the
`b`-window complete (`f - 1 ≤ W₁`) and the `c`-window covering the starts `[0, gcd f b)`.  If the
native row word is invariant along both observed shifts and the native column word is
nonincreasing along both on the classes in `Fo` modulo `d = gcd (gcd f b) c`, then the row word is
constant on the classes modulo `d`, and the column word on each class in `Fo`. -/
theorem fold_residues {f b c W₁ W₂ : ℕ} (hf : 0 < f) {Bn Cn : ℕ → ℤ}
    (Fo : ℕ → Prop) (hW₁ : f - 1 ≤ W₁) (hW₂ : Nat.gcd f b - 1 ≤ W₂)
    (hBb : ∀ x ≤ W₁, Bn ((x + b) % f) = Bn (x % f))
    (hBc : ∀ x ≤ W₂, Bn ((x + c) % f) = Bn (x % f))
    (hCb : ∀ x ≤ W₁, Fo (x % Nat.gcd (Nat.gcd f b) c) → Cn ((x + b) % f) ≤ Cn (x % f))
    (hCc : ∀ x ≤ W₂, Fo (x % Nat.gcd (Nat.gcd f b) c) → Cn ((x + c) % f) ≤ Cn (x % f)) :
    (∀ x y, x < f → y < f → x % Nat.gcd (Nat.gcd f b) c = y % Nat.gcd (Nat.gcd f b) c →
      Bn x = Bn y) ∧
    (∀ x y, x < f → y < f → x % Nat.gcd (Nat.gcd f b) c = y % Nat.gcd (Nat.gcd f b) c →
      Fo (x % Nat.gcd (Nat.gcd f b) c) → Cn x = Cn y) := by
  classical
  set d := Nat.gcd (Nat.gcd f b) c with hd
  have hdf : d ∣ f := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hdb : d ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hdc : d ∣ c := Nat.gcd_dvd_right _ _
  have he0 : 0 < Nat.gcd f b := Nat.gcd_pos_of_pos_left b hf
  have hef : Nat.gcd f b ≤ f := Nat.le_of_dvd hf (Nat.gcd_dvd_left f b)
  -- reading a residue
  have red : ∀ (z : ℤ) (u : ℕ), ∃ x : ℕ, x < f ∧ (z % (f : ℤ)).toNat = x ∧
      ((z + u) % (f : ℤ)).toNat = (x + u) % f := by
    intro z u
    obtain ⟨x, hx, -, -⟩ := resWord_shift hf (fun k => (k : ℤ)) z u
    refine ⟨(z % (f : ℤ)).toNat, toNat_emod_lt hf z, rfl, ?_⟩
    have hzx : z % (f : ℤ) = ((z % (f : ℤ)).toNat : ℤ) := by
      have := Int.emod_nonneg z (by exact_mod_cast hf.ne' : (f : ℤ) ≠ 0); omega
    have : (z + u) % (f : ℤ) = (((z % (f : ℤ)).toNat + u : ℕ) : ℤ) % f := by
      push_cast; rw [← hzx, Int.emod_add_emod]
    rw [this, ← Int.natCast_mod, Int.toNat_natCast]
  constructor
  · -- rows: two equalities
    have hRb : Function.Periodic (resWord f Bn) b := by
      intro z
      obtain ⟨x, hx, e1, e2⟩ := red z b
      unfold resWord; rw [e1, e2]; exact hBb x (by omega) |>.trans (by rw [Nat.mod_eq_of_lt hx])
    have hper := two_window_invariant (resWord_periodic Bn) hRb (fun z hz0 hz => by
      obtain ⟨x, rfl⟩ : ∃ x : ℕ, (x : ℤ) = z := ⟨z.toNat, Int.toNat_of_nonneg hz0⟩
      rw [resWord_nat, show ((x : ℤ) + c) = ((x + c : ℕ) : ℤ) by push_cast; ring, resWord_nat]
      exact hBc x (by omega)) he0
    intro x y hx hy hxy
    have := periodic_eq_of_mod hper hxy
    rwa [resWord_nat, resWord_nat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  · -- columns: two nonincreasing shifts on the classes in `Fo`
    set R : ℤ → ℤ := fun z => if Fo (z % (d : ℤ)).toNat then resWord f Cn z else 0 with hRdef
    have hcls : ∀ (z : ℤ) (u : ℕ), d ∣ u → ((z + u) % (d : ℤ)).toNat = (z % (d : ℤ)).toNat := by
      intro z u hu
      have hu' : (d : ℤ) ∣ (u : ℤ) := by exact_mod_cast hu
      rw [Int.add_emod, Int.emod_eq_zero_of_dvd hu', add_zero, Int.emod_emod]
    have hRf : Function.Periodic R f := by
      intro z
      simp only [hRdef, hcls z f hdf, resWord_periodic Cn z]
    have hxd : ∀ x : ℕ, ((x : ℤ) % (d : ℤ)).toNat = x % d := by
      intro x; rw [← Int.natCast_mod, Int.toNat_natCast]
    have hRb : ∀ z, R (z + b) ≤ R z := by
      intro z
      simp only [hRdef, hcls z b hdb]
      split_ifs with hF
      · obtain ⟨x, hx, e1, e2⟩ := red z b
        unfold resWord; rw [e1, e2]
        have hF' : Fo (x % d) := by
          rw [← e1, emod_toNat_mod hdf hf]; exact hF
        have := hCb x (by omega) hF'
        rwa [Nat.mod_eq_of_lt hx] at this
      · exact le_rfl
    have hRc : ∀ z : ℤ, 0 ≤ z → z < (Nat.gcd f b : ℤ) → R (z + c) ≤ R z := by
      intro z hz0 hz
      obtain ⟨x, rfl⟩ : ∃ x : ℕ, (x : ℤ) = z := ⟨z.toNat, Int.toNat_of_nonneg hz0⟩
      simp only [hRdef, hcls _ c hdc]
      split_ifs with hF
      · rw [resWord_nat, show ((x : ℤ) + c) = ((x + c : ℕ) : ℤ) by push_cast; ring, resWord_nat]
        rw [hxd] at hF
        exact hCc x (by omega) hF
      · exact le_rfl
    have hper := two_shift_antitone hf hRf hRb hRc
    intro x y hx hy hxy hF
    have := periodic_eq_of_mod hper hxy
    simp only [hRdef, hxd, hxy] at this
    rw [← hxy, ite_eq_left hF, ite_eq_left hF, resWord_nat, resWord_nat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
    exact this

/-! ### Carried type (d) -/

/-- A carried type-(d) chart reads the completed native words at every position, the column word
away from its two ports. -/
theorem chart_native_d {K : MarkedInner} {D F : Diagram} (hχ : (Chart.mk D K).IsProperLegal)
    (hF : (Chart.mk D K).IsChartOf F) (hcd : K.case = .d) {s t : ℤ} (hph : K.IsPhases s t) :
    (∀ x ≤ span F, closedX F x = mnB (wordB K.E) (x % K.period.toNat)) ∧
      (∀ x ≤ span F, x % K.period.toNat ≠ t.toNat → x % K.period.toNat ≠ s.toNat →
        closedY F x = mnA (wordA K.E) (x % K.period.toNat)) := by
  have hω := hχ.2.2.2
  have hW : K.W.Nonempty := by
    by_contra hW
    have := (show K.IsLegalEmpty from ⟨hω, Finset.not_nonempty_iff_eq_empty.1 hW⟩).case_a
    rw [hcd] at this; exact absurd this (by decide)
  have hl : K.IsLegalNonempty := ⟨hω, hW⟩
  have hm2 := two_le_span_of_two_le_card hχ.1 hχ.2.1
  obtain ⟨v, hv⟩ := hF
  change F = SkewGluing.translate v (K.compose D) at hv
  have hC : IsConnectedSkew (K.compose D) := hω.isConnectedSkew_compose hχ.1
  have hsp : span F = span (K.compose D) := by rw [hv, span_translate]
  refine ⟨fun x hx => ?_, fun x hx h1 h2 => ?_⟩
  · have hx' : x ≤ span (K.compose D) := hsp ▸ hx
    rw [hv, closedX_translate hC v hx']
    exact native_row_compose hl hcd hph hχ.1 hm2 x hx'
  · have hx' : x ≤ span (K.compose D) := hsp ▸ hx
    rw [hv, closedY_translate hC v hx']
    exact native_col_compose hl hcd hph hχ.1 hm2 x hx' h1 h2

/-- A chart of the inner, composed through an aligned finish, is a chart of every translate of a
composite. -/
theorem aligned_chart_of {K : MarkedInner} {χ : Chart} (hχ : χ.IsProperLegal)
    (hω : K.IsLegal) (hE : K.E = χ.parent) (hdvd : χ.period ∣ K.period) {D F : Diagram}
    (hDc : (Chart.mk D K).IsProperLegal) (hF : (Chart.mk D K).IsChartOf F) :
    ∃ B : Diagram, (Chart.mk B χ.ω).IsProperLegal ∧ (Chart.mk B χ.ω).IsChartOf F := by
  obtain ⟨B, h1, ⟨t, ht⟩, -⟩ := aligned_finish_chart hχ hω hE hdvd hDc.1 hDc.2.1
  obtain ⟨v, hv⟩ := hF
  change F = SkewGluing.translate v (K.compose D) at hv
  refine ⟨B, h1, v + t, ?_⟩
  change F = SkewGluing.translate (v + t) (χ.ω.compose B)
  rw [hv, ht, SkewGluing.translate_translate]
  rfl

theorem gcd_comm_right (f L D : ℕ) : Nat.gcd (Nat.gcd f D) L = Nat.gcd (Nat.gcd f L) D := by
  rw [Nat.gcd_assoc, Nat.gcd_comm D L, ← Nat.gcd_assoc]

/-- **`ge:two-window`, mixed roots.**  Let `P`, `S`, `T` be connected with `N_P = H + L`,
`N_S = N_T = H`, `0 < D < H`, the cut identities `ge:eq:two-cuts` at distinct edits `α`, `β ∈ [L, H]`,
the negative window `X_T(x + D) = X_S(x)` and the column inequality `Y_T(x + D) ≤ Y_S(x)` for
`0 ≤ x ≤ H - D`.  Let `S` have a proper legal chart through a full legal mixed marked inner `K` of
period `f ≥ 2`, and `T` one through `K` or through `K*`.  Under the coverage bounds `ge:eq:coverage`,
only carried type (d) survives, and `P`, `S`, `T` have proper legal charts through one full legal
type-(d) marked inner `K'` of period `d = gcd(f, L, D)`, `2 ≤ d`, `d ∣ f`, of positive width
`a mod d`; all factors are strictly smaller in occupied area, and equal Schur functions of the
children give equal outer functions. -/
theorem two_window_mixed {P S T : Diagram} {H L D α β : ℕ} (hP : IsConnectedSkew P)
    (hNP : span P = H + L) (hNS : span S = H) (hNT : span T = H) (hL : 0 < L) (hD : 0 < D)
    (hDH : D < H) (hα : L ≤ α ∧ α ≤ H) (hβ : L ≤ β ∧ β ≤ H) (hαβ : α ≠ β)
    (cutXS : ∀ x ≤ H, closedX S x = closedX P x)
    (cutYS : ∀ x ≤ H, closedY S x = closedY P x - if x = β then 1 else 0)
    (cutXT : ∀ x ≤ H, closedX T x = closedX P (x + L))
    (cutYT : ∀ x ≤ H, closedY T x = closedY P (x + L) + if x + L = α then 1 else 0)
    (hneg : ∀ x ≤ H - D, closedX T (x + D) = closedX S x)
    (hcol : ∀ x ≤ H - D, closedY T (x + D) ≤ closedY S x)
    {K : MarkedInner} {DS DT : Diagram}
    (hχS : (Chart.mk DS K).IsProperLegal) (hSc : (Chart.mk DS K).IsChartOf S)
    (hTch : ((Chart.mk DT K).IsProperLegal ∧ (Chart.mk DT K).IsChartOf T) ∨
      ((Chart.mk DT K.rotate).IsProperLegal ∧ (Chart.mk DT K.rotate).IsChartOf T))
    (hmix : K.case.IsMixed) (hf : 2 ≤ K.period)
    (hcov1 : K.period.toNat - 1 ≤ H - min L D)
    (hcov2 : Nat.gcd K.period.toNat (min L D) - 1 ≤ H - max L D) :
    K.case = .d ∧ (Chart.mk DT K).IsProperLegal ∧ (Chart.mk DT K).IsChartOf T ∧
      ∃ K' : MarkedInner, K'.IsLegal ∧ K'.case = .d ∧
        K'.period = (Nat.gcd (Nat.gcd K.period.toNat L) D : ℤ) ∧
        2 ≤ Nat.gcd (Nat.gcd K.period.toNat L) D ∧
        Nat.gcd (Nat.gcd K.period.toNat L) D ∣ K.period.toNat ∧
        K'.width = K.width % Nat.gcd (Nat.gcd K.period.toNat L) D ∧ 0 < K'.width ∧
        (∃ A : Diagram, (Chart.mk A K').IsProperLegal ∧ (Chart.mk A K').IsChartOf P ∧
          A.card < P.card ∧ K'.E.card < P.card) ∧
        ∃ BS BT : Diagram, (Chart.mk BS K').IsProperLegal ∧ (Chart.mk BS K').IsChartOf S ∧
          (Chart.mk BT K').IsProperLegal ∧ (Chart.mk BT K').IsChartOf T ∧
          BS.card < S.card ∧ K'.E.card < S.card ∧ BT.card < T.card ∧ K'.E.card < T.card ∧
          (cellSchur S = cellSchur T → cellSchur BS = cellSchur BT) := by
  have hω : K.IsLegal := hχS.2.2.2
  set f := K.period.toNat with hfdef
  have hG : (f : ℤ) = K.period := period_toNat hω
  have hf2 : 2 ≤ f := by omega
  have hST : span S = span T := by rw [hNS, hNT]
  have hLH : L < H := by omega
  have hSconn : IsConnectedSkew S := by
    obtain ⟨v, hv⟩ := hSc
    change S = SkewGluing.translate v (K.compose DS) at hv
    rw [hv]; exact isConnectedSkew_translate v (hω.isConnectedSkew_compose hχS.1)
  have pos : ∀ x ≤ span T - L, closedX S (x + L) = closedX T x := by
    intro x hx
    rw [hNT] at hx
    rw [cutXS _ (by omega), cutXT _ (by omega)]
  have neg : ∀ x ≤ span S - D, closedX T (x + D) = closedX S x := by
    intro x hx; rw [hNS] at hx; exact hneg x hx
  -- crossed orientations are impossible
  have hTK : (Chart.mk DT K).IsProperLegal ∧ (Chart.mk DT K).IsChartOf T := by
    rcases hTch with h | ⟨hχT, hTc⟩
    · exact h
    exfalso
    rcases le_total L D with hLD | hDL
    · rw [min_eq_left hLD] at hcov1
      have hχS' : (Chart.mk DS K.rotate.rotate).IsProperLegal := by
        rw [MarkedInner.rotate_rotate]; exact hχS
      have hSc' : (Chart.mk DS K.rotate.rotate).IsChartOf S := by
        rw [MarkedInner.rotate_rotate]; exact hSc
      have hmix' : K.rotate.case.IsMixed := by
        rcases hmix with h | h <;> simp [AttachCase.IsMixed, h, AttachCase.rotate]
      exact zero_port_crossed_mixed hχT hχS' hmix' hTc hSc' hST.symm (u := L) (by omega)
        (by rw [period_rotate, hNT]; omega) pos
    · rw [min_eq_right hDL] at hcov1
      exact zero_port_crossed_mixed hχS hχT hmix hSc hTc hST (u := D) (by omega)
        (by rw [hNS]; omega) neg
  obtain ⟨hχT, hTc⟩ := hTK
  have hTconn : IsConnectedSkew T := by
    obtain ⟨v, hv⟩ := hTc
    change T = SkewGluing.translate v (K.compose DT) at hv
    rw [hv]; exact isConnectedSkew_translate v (hω.isConnectedSkew_compose hχT.1)
  -- carried type (c) is excluded
  have hcd : K.case = .d := by
    rcases hmix with hcc | hcd
    · exfalso
      refine carried_c_excluded hSconn hTconn hNS hNT hD hDH hα hβ hαβ cutYS cutYT hneg hcol
        hχS hSc hχT hTc hcc (by omega) ?_
      rcases le_total L D with hLD | hDL
      · rw [min_eq_left hLD] at hcov1; exact Or.inl hcov1
      · rw [min_eq_right hDL] at hcov1; exact Or.inr hcov1
    · exact hcd
  have hW : K.W.Nonempty := by
    by_contra hW
    have := (show K.IsLegalEmpty from ⟨hω, Finset.not_nonempty_iff_eq_empty.1 hW⟩).case_a
    rw [hcd] at this; exact absurd this (by decide)
  have hl : K.IsLegalNonempty := ⟨hω, hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt; have hts := hw.t_lt; have hsv := hw.s_le
  obtain ⟨rS, cS⟩ := chart_native_d hχS hSc hcd hph
  obtain ⟨rT, cT⟩ := chart_native_d hχT hTc hcd hph
  rw [hNS] at rS cS
  rw [hNT] at rT cT
  set Bn := mnB (wordB K.E) with hBn
  set Cn := mnA (wordA K.E) with hCn
  set g := Nat.gcd (Nat.gcd f L) D with hgdef
  have hgf : g ∣ f := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgL : g ∣ L := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hgD : g ∣ D := Nat.gcd_dvd_right _ _
  -- the observed windows on the native words
  set Fo : ℕ → Prop := fun ρ => ρ ≠ t.toNat % g ∧ ρ ≠ s.toNat % g with hFo
  have foreign : ∀ x : ℕ, Fo (x % g) → x % f ≠ t.toNat ∧ x % f ≠ s.toNat := by
    intro x hx
    constructor
    · intro e; apply hx.1; rw [← Nat.mod_mod_of_dvd x hgf, e]
    · intro e; apply hx.2; rw [← Nat.mod_mod_of_dvd x hgf, e]
  have rowL : ∀ x ≤ H - L, Bn ((x + L) % f) = Bn (x % f) := by
    intro x hx
    rw [← rS _ (by omega), ← rT _ (by omega)]; exact pos x (by rw [hNT]; exact hx)
  have rowD : ∀ x ≤ H - D, Bn ((x + D) % f) = Bn (x % f) := by
    intro x hx
    rw [← rT (x + D) (by omega), ← rS x (by omega)]; exact (hneg x hx)
  have colL : ∀ x ≤ H - L, Fo (x % g) → Cn ((x + L) % f) ≤ Cn (x % f) := by
    intro x hx hF
    have hres : (x + L) % g = x % g := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hgL, add_zero, Nat.mod_mod]
    obtain ⟨a1, a2⟩ := foreign x hF
    obtain ⟨b1, b2⟩ := foreign (x + L) (by rw [hres]; exact hF)
    rw [← cS _ (by omega) b1 b2, ← cT _ (by omega) a1 a2, cutYS _ (by omega),
      cutYT _ (by omega)]
    split_ifs <;> linarith
  have colD : ∀ x ≤ H - D, Fo (x % g) → Cn ((x + D) % f) ≤ Cn (x % f) := by
    intro x hx hF
    have hres : (x + D) % g = x % g := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hgD, add_zero, Nat.mod_mod]
    obtain ⟨a1, a2⟩ := foreign x hF
    obtain ⟨b1, b2⟩ := foreign (x + D) (by rw [hres]; exact hF)
    rw [← cS _ (by omega) a1 a2, ← cT _ (by omega) b1 b2]
    exact hcol x hx
  -- the single fold
  have hfold : (∀ x y, x < f → y < f → x % g = y % g → Bn x = Bn y) ∧
      (∀ x y, x < f → y < f → x % g = y % g → Fo (x % g) → Cn x = Cn y) := by
    rcases le_total L D with hLD | hDL
    · rw [min_eq_left hLD] at hcov1 hcov2
      rw [max_eq_right hLD] at hcov2
      exact fold_residues (by omega) Fo hcov1 hcov2 rowL rowD colL colD
    · rw [min_eq_right hDL] at hcov1 hcov2
      rw [max_eq_left hDL] at hcov2
      have := fold_residues (b := D) (c := L) (by omega) (Bn := Bn) (Cn := Cn) Fo hcov1 hcov2
        rowD rowL (by rw [gcd_comm_right]; exact colD) (by rw [gcd_comm_right]; exact colL)
      rw [gcd_comm_right] at this
      exact this
  obtain ⟨hrowc, hcolc⟩ := hfold
  have hB0 : Bn 0 = 0 := by simp [hBn, mnB]
  have hBv : Bn K.width = 1 := by
    simp only [hBn, mnB, show K.width ≠ 0 by omega, ↓reduceIte]; exact hw.B_v
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgf (by omega)
  have hvd : 0 < K.width % g := by
    by_contra h0
    have := hrowc K.width 0 hvr (by omega) (by rw [Nat.zero_mod]; omega)
    rw [hB0, hBv] at this
    exact absurd this (by norm_num)
  have hg2 : 2 ≤ g := by
    by_contra h
    have : g = 1 := by omega
    rw [this, Nat.mod_one] at hvd
    omega
  -- the folded mark
  obtain ⟨K', hK'l, hK'd, hK'p, hK'w, hSK', hTK', hfL'⟩ :
      ∃ K' : MarkedInner, K'.IsLegal ∧ K'.case = .d ∧ K'.period = (g : ℤ) ∧
        K'.width = K.width % g ∧
        (∃ BS, (Chart.mk BS K').IsProperLegal ∧ (Chart.mk BS K').IsChartOf S) ∧
        (∃ BT, (Chart.mk BT K').IsProperLegal ∧ (Chart.mk BT K').IsChartOf T) ∧
        K'.period.toNat ∣ L := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd (by omega) hgf) with hgeq | hglt
    · refine ⟨K, hω, hcd, by rw [← hG, hgeq], by rw [hgeq, Nat.mod_eq_of_lt hvr],
        ⟨DS, hχS, hSc⟩, ⟨DT, hχT, hTc⟩, ?_⟩
      rw [← hfdef, ← hgeq]; exact hgL
    · have hBall : FullOrEmptyAll (mixRowSet K.E f) g f := by
        intro ρ hρ
        exact fullOrEmpty_of_const (by omega) hgf hρ (fun k hk _ => hw.mnB_eq_mem hk)
          (fun x y hx hy hxy _ => hrowc x y hx hy hxy)
      have hCoff : FullOrEmptyOff2 (mixColSet K.E f t.toNat) g f t.toNat s.toNat := by
        intro ρ hρ hρt hρs
        refine fullOrEmpty_of_const (by omega) hgf hρ (fun k hk hkρ => hw.mnA_eq_mem hk ?_)
          (fun x y hx hy hxy hxρ => hcolc x y hx hy hxy (by rw [hxρ]; exact ⟨hρt, hρs⟩))
        intro e; apply hρt; rw [← hkρ, e]
      obtain ⟨χ₀, hχ₀, hF₀, hp₀, hc₀, hw₀, -, -, -, -⟩ :=
        mixed_fold hω hW hcd hph hg2 hgf hglt hBall hCoff
      obtain ⟨χ, hχ, hpar, -, hp, hc, hwd, -⟩ := Chart.exists_parent_eq hχ₀ hF₀
      have hdvd : χ.period ∣ K.period := by
        rw [hp, hp₀, ← hG]; exact Int.natCast_dvd_natCast.2 hgf
      refine ⟨χ.ω, hχ.2.2.2, hc.trans hc₀, hp.trans hp₀, hwd.trans hw₀,
        aligned_chart_of hχ hω hpar.symm hdvd hχS hSc,
        aligned_chart_of hχ hω hpar.symm hdvd hχT hTc, ?_⟩
      change χ.period.toNat ∣ L
      rw [hp, hp₀, Int.toNat_natCast]; exact hgL
  obtain ⟨BS, hχS', hSc'⟩ := hSK'
  obtain ⟨BT, hχT', hTc'⟩ := hTK'
  have hf' : 2 ≤ K'.period := by rw [hK'p]; exact_mod_cast hg2
  obtain ⟨A, hAχ, hAc, hAP, hEP⟩ := two_window_decode hP hNP hNS hNT hL hα hβ hαβ cutXS cutYS
    cutXT cutYT hχS' hSc' hχT' hTc' (Or.inr hK'd) hf' hfL'
  have hS2 := chart_sizes hχS' hSc' hf'
  have hT2 := chart_sizes hχT' hTc' hf'
  refine ⟨hcd, hχT, hTc, K', hK'l, hK'd, hK'p, hg2, hgf, hK'w, by rw [hK'w]; exact hvd,
    ⟨A, hAχ, hAc, hAP, hEP⟩, BS, BT, hχS', hSc', hχT', hTc', hS2.1, hS2.2, hT2.1, hT2.2,
    fun hst => ?_⟩
  obtain ⟨v, hv⟩ := hSc'
  obtain ⟨v', hv'⟩ := hTc'
  change S = SkewGluing.translate v (K'.compose BS) at hv
  change T = SkewGluing.translate v' (K'.compose BT) at hv'
  rw [hv, hv', cellSchur_translate, cellSchur_translate] at hst
  exact same_mark_injective hK'l hχS'.1 hχT'.1 hst

end SkewRibbonRecognition
