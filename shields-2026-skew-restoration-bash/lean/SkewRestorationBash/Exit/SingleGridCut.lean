/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleGridContext
import SkewRestorationBash.Exit.CellsPlacedChild
import SkewRestorationBash.Exit.SingleInVarsDeriv

/-!
# The lower coefficients at an admitted grid

At an admitted grid `j p` the proper values below `j p` of a parent are those of the context, the
same number of rows and columns.  The entries at or above `j p` form a leading block lying above
every context row, so the coefficients of the forward coframe below `j p` are those of the context
alone and involve only the raws below `j p`.
-/

namespace SkewRestorationBash

namespace HeadCoeff

open Matrix SkewGluing SkewAreaInduction SkewRibbonPeriod.Response Hprod Bridge PeriodBand BandUnion

theorem det_trailing_ne_zero {p q : ℕ} (I C : Fin (p + q) → ℤ)
    (hz : ∀ (i : Fin q) (j : Fin p), I (Fin.natAdd p i) - C (Fin.castAdd q j) < 0)
    (hdet : (jtMatrix I C).det ≠ 0) :
    (jtMatrix (fun i : Fin q => I (Fin.natAdd p i)) fun i : Fin q => C (Fin.natAdd p i)).det ≠ 0 := by
  have hz' : ∀ (i : Fin q) (j : Fin p), I (Fin.natAdd p i) - (0 + C (Fin.castAdd _ j)) < 0 :=
    fun i j => by have := hz i j; omega
  have := det_jt_splice (fun i : Fin p => I (Fin.castAdd _ i)) (fun i : Fin p => C (Fin.castAdd _ i))
    (fun i : Fin q => I (Fin.natAdd p i)) (fun i : Fin q => C (Fin.natAdd p i)) 0 hz'
  have e1 : (Fin.append (fun i => 0 + I (Fin.castAdd _ i)) fun i : Fin q => I (Fin.natAdd p i)) = I := by
    funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
  have e2 : (Fin.append (fun j => 0 + C (Fin.castAdd _ j)) fun i : Fin q => C (Fin.natAdd p i)) = C := by
    funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
  rw [e1, e2] at this
  intro h0
  rw [this, h0, mul_zero] at hdet
  exact hdet rfl

/-- The coefficients of the forward coframe below the leading columns involve only the raws below
the trailing rows. -/
theorem lower_inVars_of_split {p q : ℕ} (I C : Fin (p + q) → ℤ) (d : ℕ)
    (hdet : (jtMatrix I C).det ≠ 0)
    (hz : ∀ (i : Fin q) (j : Fin p), I (Fin.natAdd p i) - C (Fin.castAdd q j) < 0)
    (hI : ∀ i : Fin q, I (Fin.natAdd p i) < d) (hC : ∀ i : Fin q, 0 ≤ C (Fin.natAdd p i))
    (a : ℕ) (hlead : ∀ j : Fin p, a < (C (Fin.castAdd q j)).toNat) :
    InVars (rawsBelow d) ((srcR I C).coeff a) := by
  have hd2 := det_trailing_ne_zero I C hz hdet
  rw [srcR_trailing_coeff I C hdet hd2 hz a hlead]
  exact srcR_coeff_below _ _ d hd2 hI hC a

theorem prefix_of_anti {n : ℕ} (I : Fin n → ℤ) (hI : StrictAnti I) (L : ℤ) :
    ∃ p : ℕ, p ≤ n ∧ ∀ i : Fin n, (i : ℕ) < p ↔ L ≤ I i := by
  classical
  by_cases h : ∃ i : Fin n, I i < L
  · let P : ℕ → Prop := fun m => ∃ h : m < n, I ⟨m, h⟩ < L
    have hP : ∃ m, P m := by obtain ⟨i, hi⟩ := h; exact ⟨i.val, i.isLt, hi⟩
    refine ⟨Nat.find hP, (Nat.find_spec hP).1.le, fun i => ?_⟩
    constructor
    · intro hi
      have := Nat.find_min hP hi
      by_contra hc
      exact this ⟨i.isLt, by simpa using not_le.mp hc⟩
    · intro hi
      by_contra hc
      have hle : Nat.find hP ≤ i := not_lt.mp hc
      obtain ⟨hlt, hIL⟩ := Nat.find_spec hP
      have := hI.antitone (show (⟨Nat.find hP, hlt⟩ : Fin n) ≤ i from hle)
      omega
  · refine ⟨n, le_rfl, fun i => ?_⟩
    simp only [i.isLt, true_iff]
    exact not_lt.mp (fun hc => h ⟨i, hc⟩)


open SkewCoframeRigidity SkewCofactorIndependence in
/-- **Coefficients below a square cut, with a bound on the rows.**  If the proper rows and columns
of a profile have a square cut before `L`, and every proper row below `L` is below `d`, every
coefficient of the forward coframe below `L` involves only the raws below `d`. -/
theorem coeff_inVars_of_cut_rows {r : ℕ} (A : Profile r) (L d : ℕ)
    (hcut : ∀ i : Fin r, A.xi i.succ < (L : ℤ) ↔ A.zeta i.castSucc < (L : ℤ))
    (hrows : ∀ i : Fin r, A.xi i.succ < (L : ℤ) → A.xi i.succ < (d : ℤ)) (a : ℕ)
    (ha : a < L) :
    InVars (rawsBelow d) ((profileForwardCoframe A).coeff a) := by
  obtain ⟨pr, hpr, hpI⟩ := prefix_of_anti (fun i : Fin r => A.xi i.succ)
    (A.xi_strictAnti.comp_strictMono Fin.strictMono_succ) (L : ℤ)
  have hpC : ∀ i : Fin r, (i : ℕ) < pr ↔ (L : ℤ) ≤ A.zeta i.castSucc := fun i =>
    (hpI i).trans (by have := hcut i; omega)
  obtain ⟨q, hq⟩ : ∃ q, pr + q = r := ⟨r - pr, by omega⟩
  have e1 := srcR_equiv (finCongr hq) (wholeProperRowFlags A) (wholeProperColFlags A)
  have hcf : profileForwardCoframe A =
      srcR (fun i : Fin (pr + q) => A.xi (Fin.cast hq i).succ)
        (fun i : Fin (pr + q) => A.zeta (Fin.cast hq i).castSucc) := e1.symm
  rw [hcf]
  have hdet : (jtMatrix (fun i : Fin (pr + q) => A.xi (Fin.cast hq i).succ)
      (fun i : Fin (pr + q) => A.zeta (Fin.cast hq i).castSucc)).det ≠ 0 := by
    have hjt : jtMatrix (fun i : Fin (pr + q) => A.xi (Fin.cast hq i).succ)
        (fun i : Fin (pr + q) => A.zeta (Fin.cast hq i).castSucc) =
        (jtMatrix (wholeProperRowFlags A) (wholeProperColFlags A)).submatrix (finCongr hq)
          (finCongr hq) := by
      ext i j; simp [jtMatrix, wholeProperRowFlags, wholeProperColFlags]
    rw [hjt, Matrix.det_submatrix_equiv_self]
    exact SkewRibbonPeriod.kappa_ne_zero_profile _
  have hlt : ∀ i : Fin (pr + q), (i : ℕ) < pr ↔ (L : ℤ) ≤ A.xi (Fin.cast hq i).succ :=
    fun i => hpI (Fin.cast hq i)
  have hltC : ∀ i : Fin (pr + q), (i : ℕ) < pr ↔ (L : ℤ) ≤ A.zeta (Fin.cast hq i).castSucc :=
    fun i => hpC (Fin.cast hq i)
  refine lower_inVars_of_split _ _ d hdet (fun i jj => ?_) (fun i => ?_) (fun i => ?_) a
    (fun jj => ?_)
  · have h1 : ¬ (L : ℤ) ≤ A.xi (Fin.cast hq (Fin.natAdd pr i)).succ :=
      fun hh => by have := (hlt _).mpr hh; simp at this
    have h2 := (hltC (Fin.castAdd _ jj)).mp (by simp)
    omega
  · have h1 : ¬ (L : ℤ) ≤ A.xi (Fin.cast hq (Fin.natAdd pr i)).succ :=
      fun hh => by have := (hlt _).mpr hh; simp at this
    exact hrows _ (by omega)
  · have := A.zeta_strictAnti (Fin.castSucc_lt_last (Fin.cast hq (Fin.natAdd pr i)))
    have := A.zeta_last
    omega
  · have h2 := (hltC (Fin.castAdd _ jj)).mp (by simp)
    omega

open SkewCoframeRigidity SkewCofactorIndependence in
/-- **Coefficients below a square cut.**  If the proper rows and columns of a profile have a square
cut before `L`, every coefficient of its forward coframe below `L` involves only the raws below
`L`. -/
theorem coeff_inVars_of_cut {r : ℕ} (A : Profile r) (L : ℕ)
    (hcut : ∀ i : Fin r, A.xi i.succ < (L : ℤ) ↔ A.zeta i.castSucc < (L : ℤ)) (a : ℕ)
    (ha : a < L) :
    InVars (rawsBelow L) ((profileForwardCoframe A).coeff a) :=
  coeff_inVars_of_cut_rows A L L hcut (fun _ h => h) a ha

open SkewCoframeRigidity SkewCofactorIndependence in
theorem hasSquareCut_iff_ints {n : ℕ} (D : BetaDiagram (n + 1)) (hDn : IsNorm D) (L : ℕ) :
    HasSquareCutBefore (Coframe.rowPos D) (Coframe.colPos D) L ↔
      ∀ i : Fin n, D.row i.succ < (L : ℤ) ↔ D.col i.castSucc < (L : ℤ) := by
  have hR : ∀ i : Fin n, (Coframe.rowPos D i : ℤ) = D.row i.succ :=
    fun i => (Coframe.row_succ_eq D hDn i).symm
  have hC : ∀ i : Fin n, (Coframe.colPos D i : ℤ) = D.col i.castSucc :=
    fun i => (Coframe.col_castSucc_eq D hDn i).symm
  constructor
  · intro h i
    have := h i
    rw [← Nat.cast_lt (α := ℤ), hR i, ← Nat.cast_lt (α := ℤ), hC i] at this
    exact this
  · intro h i
    have := h i
    rw [← hR i, ← hC i, Nat.cast_lt, Nat.cast_lt] at this
    exact this

open SkewCoframeRigidity SkewCofactorIndependence in
/-- A connected placed block has no square cut strictly inside it. -/
theorem placed_no_inner_cut {n m : ℕ} (D : BetaDiagram (n + 1)) (hDn : IsNorm D) (q t : ℕ)
    (E : BetaDiagram (m + 1)) (hpl : PlacedWith D q t E) (s : ℕ) (hqs : q < s) (hst : s ≤ t)
    (hcut : HasSquareCutBefore (Coframe.rowPos D) (Coframe.colPos D) s) : False := by
  obtain ⟨hc, hn, ht, hq, ht1, e, he1, he2⟩ := hpl
  have hints := (hasSquareCut_iff_ints D hDn s).mp hcut
  have hE : ∀ j : Fin (m + 1), ((q : ℤ) + E.row j < s ↔ (q : ℤ) + E.col j < s) := fun j => by
    have := hints (e j).val
    rw [Coframe.row_succ_eq D hDn, Coframe.col_castSucc_eq D hDn, he1 j, he2 j] at this
    exact this
  have h0 : E.row 0 = (Coframe.span E : ℤ) := Coframe.row_zero_eq E hn
  have hstep : ∀ j : Fin m, ((s : ℤ) - q ≤ E.row j.castSucc) → ((s : ℤ) - q ≤ E.row j.succ) := by
    intro j hj
    have h1 : ¬ ((q : ℤ) + E.row j.castSucc < s) := by omega
    have h2 : ¬ ((q : ℤ) + E.col j.castSucc < s) := fun hh => h1 ((hE _).mpr hh)
    have h3 : E.col j.castSucc ≤ E.row j.succ := by
      have := hc.2 j.castSucc (by simp)
      exact this
    omega
  have hall : ∀ j : Fin (m + 1), ((s : ℤ) - q ≤ E.row j) := by
    intro j
    induction' j using Fin.induction with j ih
    · omega
    · exact hstep j ih
  have hlast := hall (Fin.last m)
  have h1 : ¬ ((q : ℤ) + E.row (Fin.last m) < s) := by omega
  have h2 : ¬ ((q : ℤ) + E.col (Fin.last m) < s) := fun hh => h1 ((hE _).mpr hh)
  have h3 : E.col (Fin.last m) = 0 := hn
  omega

open SkewCoframeRigidity SkewCofactorIndependence in
/-- The proper rows and columns of a profile whose values below `q` are those of a context board
have a square cut before `q`. -/
theorem cut_of_values {r k : ℕ} (A : Profile r) (K : BetaDiagram (k + 1)) (q : ℕ)
    (hK0 : K.row 0 = (q : ℤ))
    (hctxR : ∀ x : ℤ, x < q → ((∃ i : Fin r, A.xi i.succ = x) ↔ ∃ i : Fin k, x = rowSeq K i))
    (hctxC : ∀ x : ℤ, x < q →
      ((∃ i : Fin r, A.zeta i.castSucc = x) ↔ ∃ i : Fin k, x = colSeq K (i + 1)))
    :
    ∀ i : Fin r, A.xi i.succ < (q : ℤ) ↔ A.zeta i.castSucc < (q : ℤ) := by
  have hRK : StrictMono fun i : Fin k => rowSeq K i := fun a b hab =>
    rowSeq_lt K (Fin.lt_def.mp hab) (by omega)
  have hCK : StrictMono fun i : Fin k => colSeq K (i + 1) := fun a b hab =>
    colSeq_lt K (by have := Fin.lt_def.mp hab; omega) (by omega)
  have hrowK : ∀ i : Fin k, rowSeq K i < q := fun i => by
    have h1 := rowSeq_lt K (show (i : ℕ) < k by omega) (by omega)
    have h2 : rowSeq K k = K.row 0 := by
      rw [rowSeq_apply K k (by omega)]; congr 1; apply Fin.ext; simp
    omega
  have hcolK : ∀ i : Fin k, colSeq K (i + 1) < q := fun i => by
    have h1 := colSeq_lt_rowSeq K (show (i : ℕ) + 1 < k + 1 by omega)
    have h2 : rowSeq K ((i : ℕ) + 1) ≤ rowSeq K k := by
      rcases Nat.lt_or_ge ((i : ℕ) + 1) k with h | h
      · exact (rowSeq_lt K h (by omega)).le
      · have : (i : ℕ) + 1 = k := by omega
        rw [this]
    have h3 : rowSeq K k = K.row 0 := by
      rw [rowSeq_apply K k (by omega)]; congr 1; apply Fin.ext; simp
    omega
  obtain ⟨pr, hpr, hpI⟩ := exists_split (n := r) (k := k) (b := 0)
    (fun i : Fin r => A.xi i.succ) (A.xi_strictAnti.comp_strictMono Fin.strictMono_succ)
    ((q : ℤ) - 1) (fun i : Fin k => rowSeq K i) (fun _ : Fin 0 => (0 : ℤ)) hRK
    (fun x y h => absurd x.elim0 id) (fun i j => j.elim0) (by
      intro x
      simp only [Set.range_eq_empty, Set.union_empty, Set.mem_range]
      constructor
      · rintro ⟨i, hi, hx⟩
        obtain ⟨i', hi'⟩ := (hctxR x (by omega)).mp ⟨i, hi⟩
        exact ⟨i', hi'.symm⟩
      · rintro ⟨i, hi⟩
        obtain ⟨i', hi'⟩ := (hctxR x (by have := hrowK i; omega)).mpr ⟨i, hi.symm⟩
        exact ⟨i', hi', by have := hrowK i; omega⟩)
  obtain ⟨pc, hpc, hpC⟩ := exists_split (n := r) (k := k) (b := 0)
    (fun i : Fin r => A.zeta i.castSucc)
    (A.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc) ((q : ℤ) - 1)
    (fun i : Fin k => colSeq K (i + 1)) (fun _ : Fin 0 => (0 : ℤ)) hCK
    (fun x y h => absurd x.elim0 id) (fun i j => j.elim0) (by
      intro x
      simp only [Set.range_eq_empty, Set.union_empty, Set.mem_range]
      constructor
      · rintro ⟨i, hi, hx⟩
        obtain ⟨i', hi'⟩ := (hctxC x (by omega)).mp ⟨i, hi⟩
        exact ⟨i', hi'.symm⟩
      · rintro ⟨i, hi⟩
        obtain ⟨i', hi'⟩ := (hctxC x (by have := hcolK i; omega)).mpr ⟨i, hi.symm⟩
        exact ⟨i', hi', by have := hcolK i; omega⟩)
  intro i
  have h1 := hpI i
  have h2 := hpC i
  have h3 : pr = pc := by omega
  subst h3
  omega

open SkewCoframeRigidity SkewCofactorIndependence in
/-- The lower coefficients of the forward coframe of a profile whose proper values below `q` are
those of a context board. -/
theorem lower_coeff_inVars_of_values {r k : ℕ} (A : Profile r) (K : BetaDiagram (k + 1)) (q : ℕ)
    (hK0 : K.row 0 = (q : ℤ))
    (hctxR : ∀ x : ℤ, x < q → ((∃ i : Fin r, A.xi i.succ = x) ↔ ∃ i : Fin k, x = rowSeq K i))
    (hctxC : ∀ x : ℤ, x < q →
      ((∃ i : Fin r, A.zeta i.castSucc = x) ↔ ∃ i : Fin k, x = colSeq K (i + 1)))
    (a : ℕ) (ha : a < q) :
    InVars (rawsBelow q) ((profileForwardCoframe A).coeff a) :=
  coeff_inVars_of_cut A q (cut_of_values A K q hK0 hctxR hctxC) a ha

open SkewRibbonPeriod in
/-- **The lower coefficients at an admitted grid** (no head is assumed).  Below `j p` every
coefficient of the parent's forward coframe is a quotient of polynomials in the raws below `j p`. -/
theorem lower_coeff_inVars {p : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H) {j : ℕ}
    (hj : 0 < j) (hadm : BandsFeasible p H j) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hjn : j * p ≤ N0) (a : ℕ)
    (ha : a < j * p) :
    InVars (rawsBelow (j * p)) ((profileForwardCoframe (cellProfile H).2).coeff a) :=
  lower_coeff_inVars_of_values (cellProfile H).2 (profileBetaDiagram (contextProfile hp hj hadm))
    (j * p)
    (by
      change (contextProfile hp hj hadm).xi 0 = _
      unfold contextProfile
      rw [flagProfile_xi_zero])
    (fun x hx => context_rows_values hp hD hj hadm hN hjn x hx)
    (fun x hx => context_cols_values hp hD hj hadm hN hjn x hx) a ha

open SkewRibbonPeriod SkewCoframeRigidity SkewCofactorIndependence in
/-- **The square cuts at a grid with no positive head.**  If no interior component begins at
`j p`, the proper rows and columns have square cuts before `j p` and before `j p + 1`. -/
theorem cuts_of_no_head {p : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H) {j : ℕ}
    (hj : 0 < j) (hadm : BandsFeasible p H j) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hjn : j * p ≤ N0)
    (hnone : ∀ Y ∈ edgeComponents (interior H),
      minContent Y ≠ minContent H + ((j * p : ℕ) : ℤ)) :
    (∀ i : Fin (cellProfile H).1,
      (cellProfile H).2.xi i.succ < ((j * p : ℕ) : ℤ) ↔
        (cellProfile H).2.zeta i.castSucc < ((j * p : ℕ) : ℤ)) ∧
    (∀ i : Fin (cellProfile H).1,
      (cellProfile H).2.xi i.succ < ((j * p + 1 : ℕ) : ℤ) ↔
        (cellProfile H).2.zeta i.castSucc < ((j * p + 1 : ℕ) : ℤ)) := by
  have hDn : IsNorm (profileBetaDiagram (cellProfile H).2) := (cellProfile H).2.zeta_last
  have hcut0 : ∀ i : Fin (cellProfile H).1,
      (cellProfile H).2.xi i.succ < ((j * p : ℕ) : ℤ) ↔
        (cellProfile H).2.zeta i.castSucc < ((j * p : ℕ) : ℤ) :=
    cut_of_values (cellProfile H).2 (profileBetaDiagram (contextProfile hp hj hadm)) (j * p)
      (by
        change (contextProfile hp hj hadm).xi 0 = _
        unfold contextProfile
        rw [flagProfile_xi_zero])
      (fun x hx => context_rows_values hp hD hj hadm hN hjn x hx)
      (fun x hx => context_cols_values hp hD hj hadm hN hjn x hx)
  refine ⟨hcut0, ?_⟩
  by_contra hne
  have hnc : ¬ HasSquareCutBefore (Coframe.rowPos (profileBetaDiagram (cellProfile H).2))
      (Coframe.colPos (profileBetaDiagram (cellProfile H).2)) (j * p + 1) := fun hc =>
    hne ((hasSquareCut_iff_ints _ hDn _).mp hc)
  obtain ⟨q, t, hq, ht, hpl⟩ := cells_crossing_of_not_cut (Bridge.profileBetaDiagram_connected _) hDn hnc
  obtain ⟨m, E, hpw⟩ := (placedPositiveComponent_iff _ _ _).mp hpl
  by_cases hlt : q < j * p
  · exact placed_no_inner_cut _ hDn q t E hpw (j * p) hlt (by omega)
      ((hasSquareCut_iff_ints _ hDn _).mpr hcut0)
  · have hqe : q = j * p := by omega
    subst hqe
    obtain ⟨Y, hY, -, hmin⟩ := cells_placed_component hD (c := j * p) (S := t - j * p)
      (by rw [Nat.add_sub_cancel' (by omega)]; exact hpl)
    exact hnone Y hY (by omega)

open SkewRibbonPeriod SkewCoframeRigidity SkewCofactorIndependence in
/-- **An end with no positive head at the grid.**  If no interior component begins at `j p`, the
coefficient of `z^{j p}` of the parent's forward coframe has zero derivative in every raw above
`h_{j p}`: absence and a genuine unit contribute only raws up to `h_{j p}`. -/
theorem no_head_gradient {p : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H) {j : ℕ}
    (hj : 0 < j) (hadm : BandsFeasible p H j) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hjn : j * p ≤ N0)
    (hnone : ∀ Y ∈ edgeComponents (interior H),
      minContent Y ≠ minContent H + ((j * p : ℕ) : ℤ))
    (M : ℕ+) (hM : j * p < (M : ℕ)) :
    gradK M ((profileForwardCoframe (cellProfile H).2).coeff (j * p)) = 0 := by
  have hcut1 := (cuts_of_no_head hp hD hj hadm hN hjn hnone).2
  have := coeff_inVars_of_cut (cellProfile H).2 (j * p + 1) hcut1 (j * p) (by omega)
  exact Hprod.InVars.gradK_eq_zero_of_le this M (by omega)

end HeadCoeff

end SkewRestorationBash
