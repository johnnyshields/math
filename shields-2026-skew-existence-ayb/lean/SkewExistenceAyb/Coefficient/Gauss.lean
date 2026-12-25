/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.CutWindowBridge
import SkewExistenceAyb.Coefficient.Initial

/-!
# The Gauss valuation of the first input difference

The last assertion of `lem:first-coefficient` of `shields-2026-skew-existence-ayb.tex`: at every
rational prime the Gauss valuation of the first nonzero input difference of two connected words is
zero, and two such differences proportional over `ℚ` have ratio `±1`.

The proof reads the last common cut decomposition of `sc:last-common-cut` in the coframe paper on
the two beta diagrams of the supports: the leading Laurent term of the first differing coefficient
is a monomial ratio, or a difference of two distinct ones.
-/

namespace SkewExistenceAyb.Coefficient

open SkewGluing SkewRestorationClock.Words MvPolynomial Matrix
open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.RowCap
open SkewCoframeRigidity.LastCut

/-! ## The first differing coefficient of two beta diagrams -/

section Beta

variable {n m : ℕ}

private theorem coeff_off {A : BetaDiagram (n + 1)} {B : BetaDiagram (m + 1)} {c : ℕ} {v : ℕ}
    (P : PrefixData A B c v) (hA : A.Connected) (hNA : A.Normalized) (hNB : B.Normalized)
    (hvn : v < n)
    (hB' : ∀ l, l < m → (c : ℤ) < properCol B l → properCol A v < properCol B l) :
    (physCoframe A).coeff (properCol A v).toNat - (physCoframe B).coeff (properCol A v).toNat
      = properSol A v := by
  have hcv : (c : ℤ) < properCol A v := by
    by_contra hle
    exact absurd ((P.colsA v hvn).mp (not_lt.mp hle)) (lt_irrefl v)
  rw [physCoframe_coeff_col A hNA hvn,
    physCoframe_coeff_of_not_col B hNB (by omega) (fun l hl h => by
      have := hB' l hl (by omega)
      omega), sub_zero]

private theorem lu_side {A : BetaDiagram (n + 1)} {B : BetaDiagram (m + 1)} {c : ℕ} {v : ℕ}
    (P : PrefixData A B c v) (hA : A.Connected) (hB : B.Connected) (hNA : A.Normalized)
    (hNB : B.Normalized) (hvn : v < n)
    (hB' : ∀ l, l < m → (c : ℤ) < properCol B l → properCol A v < properCol B l) :
    ∃ b : ℕ, (∀ k < b, (physCoframe A).coeff k = (physCoframe B).coeff k) ∧
      (physCoframe A).coeff b ≠ (physCoframe B).coeff b ∧
      LU ((physCoframe A).coeff b - (physCoframe B).coeff b) := by
  obtain ⟨h1, h2⟩ := P.side hA hB hNA hNB hvn hB'
  refine ⟨_, h1, h2, ?_⟩
  rw [coeff_off P hA hNA hNB hvn hB']
  exact lu_solves (properArr A hA hNA) (properArr_solves A hA hNA) ⟨v, hvn⟩

private theorem swap_result {A : BetaDiagram (n + 1)} {B : BetaDiagram (m + 1)}
    (h : ∃ b : ℕ, (∀ k < b, (physCoframe A).coeff k = (physCoframe B).coeff k) ∧
      (physCoframe A).coeff b ≠ (physCoframe B).coeff b ∧
      LU ((physCoframe A).coeff b - (physCoframe B).coeff b)) :
    ∃ b : ℕ, (∀ k < b, (physCoframe B).coeff k = (physCoframe A).coeff k) ∧
      (physCoframe B).coeff b ≠ (physCoframe A).coeff b ∧
      LU ((physCoframe B).coeff b - (physCoframe A).coeff b) := by
  obtain ⟨b, h1, h2, h3⟩ := h
  refine ⟨b, fun k hk => (h1 k hk).symm, h2.symm, ?_⟩
  rw [← neg_sub]
  exact h3.neg

/-- At the first coefficient where the coframes of two distinct connected diagrams of one span
differ, the difference has a primitive initial form. -/
theorem lu_first_coeff (A : BetaDiagram (n + 1)) (B : BetaDiagram (m + 1))
    (hA : A.Connected) (hB : B.Connected) (hNA : A.Normalized) (hNB : B.Normalized)
    (hM : A.row 0 = B.row 0) (hdist : Distinct A B) :
    ∃ b : ℕ, (∀ k < b, (physCoframe A).coeff k = (physCoframe B).coeff k) ∧
      (physCoframe A).coeff b ≠ (physCoframe B).coeff b ∧
      LU ((physCoframe A).coeff b - (physCoframe B).coeff b) := by
  classical
  obtain ⟨k₀, hk₀⟩ := exists_isFirstDiff hNA hNB hdist
  obtain ⟨c, hc⟩ := exists_isLastCut hA hB hNA hNB hk₀
  have hk0M : (k₀ : ℤ) < A.row 0 := flagsDiffer_lt A B hM hk₀.1
  have hcM : (c : ℤ) < A.row 0 := by have := hc.1; omega
  have hagree : ∀ k : ℕ, k ≤ c → (HasRow A k ↔ HasRow B k) ∧ (HasCol A k ↔ HasCol B k) := by
    intro k hk
    have := hk₀.2 k (by have := hc.1; omega)
    unfold FlagsDiffer at this
    push Not at this
    exact this
  obtain ⟨v, P⟩ := prefix_data A B hA hB hNA hNB hM hcM hagree hc.2.1.1
  have yA := (properArr A hA hNA).y_lt
  have yB := (properArr B hB hNB).y_lt
  by_cases hvn : v < n
  · have hcA : (c : ℤ) < properCol A v := by
      by_contra hle
      exact absurd ((P.colsA v hvn).mp (not_lt.mp hle)) (lt_irrefl v)
    by_cases hvm : v < m
    · have hcB : (c : ℤ) < properCol B v := by
        by_contra hle
        exact absurd ((P.colsB v hvm).mp (not_lt.mp hle)) (lt_irrefl v)
      rcases lt_trichotomy (properCol A v) (properCol B v) with hlt | heq | hgt
      · refine lu_side P hA hB hNA hNB hvn (fun l hl hcl => ?_)
        have hlv : ¬ l < v := fun h => by have := (P.colsB l hl).mpr h; omega
        have : properCol B v ≤ properCol B l := by
          rcases eq_or_lt_of_le (show v ≤ l by omega) with h | h
          · rw [h]
          · exact (yB v l h hl).le
        omega
      · obtain ⟨E, E', hF⟩ := P.forkBase hA hB hNA hNB hvn hvm heq
        have hne := blocks_distinct hA hB hNA hNB hM hk₀ hc P hF hvn
        have F : Fork (properArr A hA hNA) (properArr B hB hNB) v (properCol A v) E E' :=
          { toForkBase := hF, ne := hne }
        refine ⟨(properCol A v).toNat, ?_, P.coeff_ne_fork hA hB hNA hNB hvn hvm heq F, ?_⟩
        · apply P.coeff_below hA hB hNA hNB
          · intro l hl hcl
            have hlv : ¬ l < v := fun h => by have := (P.colsA l hl).mpr h; omega
            have h1 : properCol A v ≤ properCol A l := by
              rcases eq_or_lt_of_le (show v ≤ l by omega) with h | h
              · rw [h]
              · exact (yA v l h hl).le
            omega
          · intro l hl hcl
            have hlv : ¬ l < v := fun h => by have := (P.colsB l hl).mpr h; omega
            have h1 : properCol B v ≤ properCol B l := by
              rcases eq_or_lt_of_le (show v ≤ l by omega) with h | h
              · rw [h]
              · exact (yB v l h hl).le
            omega
        · rw [physCoframe_coeff_col A hNA hvn, heq, physCoframe_coeff_col B hNB hvm]
          exact lu_fork F (properArr_solves A hA hNA) (properArr_solves B hB hNB)
            (properArr_solves A hA hNA)
      · refine swap_result (lu_side P.symm hB hA hNB hNA hvm (fun l hl hcl => ?_))
        have hlv : ¬ l < v := fun h => by have := (P.colsA l hl).mpr h; omega
        have : properCol A v ≤ properCol A l := by
          rcases eq_or_lt_of_le (show v ≤ l by omega) with h | h
          · rw [h]
          · exact (yA v l h hl).le
        omega
    · refine lu_side P hA hB hNA hNB hvn (fun l hl hcl => ?_)
      have := (P.colsB l hl).mpr (by omega)
      omega
  · by_cases hvm : v < m
    · refine swap_result (lu_side P.symm hB hA hNB hNA hvm (fun l hl hcl => ?_))
      have := (P.colsA l hl).mpr (by omega)
      omega
    · exfalso
      have hnv : n = v := le_antisymm (by omega) P.v_le_n
      have hmv : m = v := le_antisymm (by omega) P.v_le_m
      have hrows : ∀ k : ℤ, HasRow A k ↔ HasRow B k := by
        intro k
        rw [hasRow_iff A, hasRow_iff B, hM]
        constructor
        · rintro (h | ⟨l, hl, hlk⟩)
          · exact Or.inl h
          · exact Or.inr ⟨l, by omega, by rw [← P.agree_x l (by omega)]; exact hlk⟩
        · rintro (h | ⟨l, hl, hlk⟩)
          · exact Or.inl h
          · exact Or.inr ⟨l, by omega, by rw [P.agree_x l (by omega)]; exact hlk⟩
      have hcols : ∀ k : ℤ, HasCol A k ↔ HasCol B k := by
        intro k
        rw [hasCol_iff A hNA, hasCol_iff B hNB]
        constructor
        · rintro (h | ⟨l, hl, hlk⟩)
          · exact Or.inl h
          · exact Or.inr ⟨l, by omega, by rw [← P.agree_y l (by omega)]; exact hlk⟩
        · rintro (h | ⟨l, hl, hlk⟩)
          · exact Or.inl h
          · exact Or.inr ⟨l, by omega, by rw [P.agree_y l (by omega)]; exact hlk⟩
      rcases hk₀.1 with h | h
      · exact h (hrows _)
      · exact h (hcols _)

end Beta

/-! ## Integrality of the determinants -/

/-- The integral polynomials inside the letter ring. -/
noncomputable abbrev integral : Subring Lambda := integerLift.range

theorem hh_integral (k : ℤ) : (SkewGluing.hh k : Lambda) ∈ integral :=
  ⟨Base.complete k, complete_eq_hh k⟩

theorem det_integral {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι Lambda)
    (h : ∀ i j, M i j ∈ integral) : M.det ∈ integral := by
  rw [det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun t _ => h _ _) _

theorem properMatrix_integral {A : Diagram} (S : Seats A) (i j : Fin S.rows) :
    S.properMatrix i j ∈ integral := by
  have e : S.properMatrix i j = SkewGluing.hh ((S.properX i : ℤ) - S.properY j) := by
    simp only [Seats.properMatrix, of_apply]
  rw [e]
  exact hh_integral _

theorem properDet_integral {A : Diagram} (S : Seats A) : S.properDet ∈ integral := by
  rw [← S.det_properMatrix]
  exact det_integral _ (properMatrix_integral S)

theorem clearedNum_integral {A : Diagram} (S : Seats A) (i : ℕ) : clearedNum S i ∈ integral := by
  unfold clearedNum
  split_ifs
  · exact properDet_integral S
  refine sum_mem fun j _ => ?_
  split_ifs
  swap
  · exact zero_mem _
  rw [Seats.numer, Pi.neg_apply]
  refine neg_mem ?_
  change (∑ k, S.properMatrix.adjugate j k * S.forcing k) ∈ _
  refine sum_mem fun k _ => mul_mem ?_ ?_
  · rw [adjugate_apply]
    refine det_integral _ fun a b => ?_
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact properMatrix_integral S _ _
  · rw [Seats.forcing, ← hh_natCast]
    exact hh_integral _

/-- The initial form of a proper determinant is a monomial. -/
theorem properDet_initial_mono {A : Diagram} (S : Seats A) :
    Mono (Base.initialForm SkewCoframeRigidity.RowCap.sqWeight (S.properDet : CompleteRing)) := by
  have e : (board (fun i => (S.properX i : ℤ)) fun i => (S.properY i : ℤ)) = S.properMatrix := by
    ext i j
    simp only [board, Seats.properMatrix, of_apply, complete_eq_hh]
  have h := board_lm_initial (x := fun i => (S.properX i : ℤ)) (y := fun i => (S.properY i : ℤ))
    (fun a b h => Int.ofNat_lt.mpr (S.properX_mono h))
    (fun a b h => Int.ofNat_lt.mpr (S.properY_mono h))
    (fun i => Int.ofNat_le.mpr (S.properY_le i))
  rw [e, S.det_properMatrix] at h
  exact h

/-! ## The beta diagram of a connected word -/

theorem evalAt_phys (p : Lambda) : evalAt physLetters p = toFrac p := by
  have : (evalAt physLetters : Lambda →+* K) = toFrac := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) (fun k => ?_)
    · have : ((evalAt physLetters).comp C : ℚ →+* K) = toFrac.comp C := Subsingleton.elim _ _
      exact DFunLike.congr_fun this q
    · rw [evalAt_X]
      change SkewCoframeRigidity.LastCut.hh (k : ℤ) = _
      rw [SkewCoframeRigidity.LastCut.hh, complete_eq_hh, SkewGluing.hh_natCast]
      exact congrArg toFrac (hPos_pnat k)
  rw [this]

theorem betaOf_connected {A : Diagram} (S : Seats A) :
    (betaOf S.x S.y S.x_mono S.y_mono S.y_lt_x).Connected := by
  refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
  have hi' : i.val < S.rows := by omega
  set j : Fin S.rows := ⟨S.rows - 1 - i.val, by omega⟩ with hj
  have e1 : i.rev = j.succ := Fin.ext (by simp only [Fin.val_rev, Fin.val_succ, hj]; omega)
  have e2 : (⟨i.val + 1, hi⟩ : Fin (S.rows + 1)).rev = j.castSucc :=
    Fin.ext (by simp only [Fin.val_rev, Fin.val_castSucc, hj]; omega)
  change (S.y i.rev : ℤ) ≤ S.x (⟨i.val + 1, hi⟩ : Fin (S.rows + 1)).rev
  rw [e1, e2]
  exact_mod_cast S.y_succ_le j

theorem coframe_betaOf {A : Diagram} (hA : IsConnectedSkew A) (S : Seats A) (i : ℕ) :
    (physCoframe (betaOf S.x S.y S.x_mono S.y_mono S.y_lt_x)).coeff i = uA hA i := by
  have hdet : evalAt physLetters S.properDet ≠ 0 := by
    rw [evalAt_phys]
    exact toFrac_ne_zero.mpr S.properDet_ne_zero
  have h0 : physLetters 0 = 1 := by simp [physLetters]
  have h := coeff_coframe S.x S.y S.x_mono S.y_mono S.y_lt_x S rfl (fun _ => rfl)
    (fun _ => rfl) h0 hdet i
  rw [evalAt_phys, evalAt_phys] at h
  rw [uA_eq_cleared hA S]
  exact (eq_div_iff S.properDet_map_ne_zero).mpr h

/-! ## The Gauss valuation -/

/-- **Gauss valuation zero at every rational prime**: `x` is a quotient of two integer polynomials
in the letters, neither of which vanishes modulo any prime. -/
def GaussUnit (x : HField) : Prop :=
  ∃ n d : Base.CompleteRing,
    (∀ ℓ : ℕ, ℓ.Prime → MvPolynomial.map (Int.castRingHom (ZMod ℓ)) n ≠ 0) ∧
    (∀ ℓ : ℕ, ℓ.Prime → MvPolynomial.map (Int.castRingHom (ZMod ℓ)) d ≠ 0) ∧
    x * toFrac (integerLift d) = toFrac (integerLift n)

theorem GaussUnit.ne_zero {x : HField} (h : GaussUnit x) : x ≠ 0 := by
  obtain ⟨n, d, hn, -, e⟩ := h
  rintro rfl
  rw [zero_mul] at e
  have h1 : integerLift n = 0 := toFrac_injective (by rw [map_zero]; exact e.symm)
  have h2 : n = 0 := integerLift_injective (by rw [h1, map_zero])
  exact hn 2 Nat.prime_two (by rw [h2, map_zero])

theorem GaussUnit.neg {x : HField} (h : GaussUnit x) : GaussUnit (-x) := by
  obtain ⟨n, d, hn, hd, e⟩ := h
  exact ⟨-n, d, fun ℓ hℓ => by rw [map_neg]; exact neg_ne_zero.mpr (hn ℓ hℓ), hd,
    by rw [neg_mul, e, map_neg, map_neg]⟩

/-- **`lem:first-coefficient`, the Gauss valuation.**  For two connected words of one span whose
inputs first differ at `l`, the difference at `l` has Gauss valuation zero at every prime. -/
theorem gaussUnit_first_difference {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hspan : span A = span B) {l : ℕ} (hlow : ∀ i < l, uA hA i = uA hB i)
    (hne : uA hA l ≠ uA hB l) : GaussUnit (uA hB l - uA hA l) := by
  classical
  obtain ⟨S⟩ := nonempty_seats hA
  obtain ⟨T⟩ := nonempty_seats hB
  set DA := betaOf S.x S.y S.x_mono S.y_mono S.y_lt_x with hDA
  set DB := betaOf T.x T.y T.x_mono T.y_mono T.y_lt_x with hDB
  have cA : ∀ i, (physCoframe DA).coeff i = uA hA i := coframe_betaOf hA S
  have cB : ∀ i, (physCoframe DB).coeff i = uA hB i := coframe_betaOf hB T
  have nA : DA.Normalized := by
    intro _
    have e : (⟨S.rows + 1 - 1, by omega⟩ : Fin (S.rows + 1)) = Fin.last S.rows := Fin.ext rfl
    change (S.y (Fin.rev ⟨S.rows + 1 - 1, by omega⟩) : ℤ) = 0
    rw [e, Fin.rev_last, S.y_zero, Nat.cast_zero]
  have nB : DB.Normalized := by
    intro _
    have e : (⟨T.rows + 1 - 1, by omega⟩ : Fin (T.rows + 1)) = Fin.last T.rows := Fin.ext rfl
    change (T.y (Fin.rev ⟨T.rows + 1 - 1, by omega⟩) : ℤ) = 0
    rw [e, Fin.rev_last, T.y_zero, Nat.cast_zero]
  have hM : DA.row 0 = DB.row 0 := by
    change (S.x (Fin.rev 0) : ℤ) = T.x (Fin.rev 0)
    rw [Fin.rev_zero, Fin.rev_zero, S.x_last, T.x_last, hspan]
  have hdist : Distinct DA DB := by
    by_contra hcon
    apply hne
    have same : ∀ k : ℤ, (HasRow DA k ↔ HasRow DB k) ∧ (HasCol DA k ↔ HasCol DB k) := by
      intro k
      have h : ¬ FlagsDiffer DA DB k := fun h => hcon ⟨k, h⟩
      unfold FlagsDiffer at h
      push Not at h
      exact h
    have mem : ∀ {r : ℕ} (f : Fin (r + 1) → ℕ) (k : ℕ),
        (∃ i : Fin (r + 1), ((f i.rev : ℕ) : ℤ) = (k : ℤ)) ↔ ∃ i, f i = k := by
      intro r f k
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i.rev, by exact_mod_cast hi⟩
      · rintro ⟨i, hi⟩; exact ⟨i.rev, by rw [Fin.rev_rev]; exact_mod_cast hi⟩
    have hX : ∀ k, k ∈ boundaryX A ↔ k ∈ boundaryX B := by
      intro k
      rw [S.mem_boundaryX, T.mem_boundaryX, ← mem S.x, ← mem T.x]
      exact (same k).1
    have hY : ∀ k, k ∈ boundaryY A ↔ k ∈ boundaryY B := by
      intro k
      rw [S.mem_boundaryY, T.mem_boundaryY, ← mem S.y, ← mem T.y]
      exact (same k).2
    have h := isInput_uA hA
    have : uA hA = uA hB := eq_uA hB
      ⟨fun k hk => h.support k (by rwa [hY k]), h.head,
        fun k hk hkN => h.test k (by rwa [hX k]) (hspan ▸ hkN)⟩
    rw [this]
  obtain ⟨b, h1, h2, h3⟩ := lu_first_coeff DA DB (betaOf_connected S) (betaOf_connected T)
    nA nB hM hdist
  have hbl : b = l := by
    rcases lt_trichotomy b l with h | h | h
    · exact absurd (by rw [cA, cB, hlow b h]) h2
    · exact h
    · exact absurd (by rw [← cA, ← cB]; exact h1 l h) hne
  subst hbl
  have h3' : LU (uA hB b - uA hA b) := by
    rw [← cA, ← cB, ← neg_sub]
    exact h3.neg
  -- clear the two proper determinants
  have hdS := properDet_integral S
  have hdT := properDet_integral T
  obtain ⟨dS, edS⟩ := hdS
  obtain ⟨dT, edT⟩ := hdT
  obtain ⟨num, enum⟩ : clearedNum T b * S.properDet - clearedNum S b * T.properDet ∈ integral :=
    sub_mem (mul_mem (clearedNum_integral T b) (properDet_integral S))
      (mul_mem (clearedNum_integral S b) (properDet_integral T))
  have ed : integerLift (dS * dT) = S.properDet * T.properDet := by
    rw [map_mul, edS, edT]
  have hd0 : integerLift (dS * dT) ≠ 0 := by
    rw [ed]
    exact mul_ne_zero S.properDet_ne_zero T.properDet_ne_zero
  have hdm : Mono
      (Base.initialForm SkewCoframeRigidity.RowCap.sqWeight (integerLift (dS * dT))) := by
    rw [ed, Base.initialForm_mul S.properDet_ne_zero T.properDet_ne_zero]
    exact (properDet_initial_mono S).mul (properDet_initial_mono T)
  have e : (uA hB b - uA hA b) * toFrac (integerLift (dS * dT)) = toFrac (integerLift num) := by
    have dS0 : toFrac (S.properDet : CompleteRing) ≠ 0 := toFrac_ne_zero.mpr S.properDet_ne_zero
    have dT0 : toFrac (T.properDet : CompleteRing) ≠ 0 := toFrac_ne_zero.mpr T.properDet_ne_zero
    rw [ed, enum, uA_eq_cleared hA S, uA_eq_cleared hB T, map_sub, map_mul, map_mul, map_mul]
    change (toFrac (clearedNum T b) / toFrac T.properDet
      - toFrac (clearedNum S b) / toFrac S.properDet)
        * (toFrac S.properDet * toFrac T.properDet) = _
    field_simp
  obtain ⟨pn, pd⟩ := prim_of_lu h3' hd0 hdm e
  have out : ∀ a : Base.CompleteRing, Prim (integerLift a) →
      ∀ ℓ : ℕ, ℓ.Prime → MvPolynomial.map (Int.castRingHom (ZMod ℓ)) a ≠ 0 := by
    rintro a ⟨a', ha, h⟩
    rwa [integerLift_injective ha] at h
  exact ⟨num, dS * dT, out _ pn, out _ pd, e⟩

/-- **Two Gauss units proportional over `ℚ` have ratio `±1`.** -/
theorem GaussUnit.ratio_eq_one_or {x y : HField} (hx : GaussUnit x) (hy : GaussUnit y) (q : ℚ)
    (h : y = algebraMap ℚ HField q * x) : q = 1 ∨ q = -1 := by
  obtain ⟨n, d, hn, hd, e⟩ := hx
  obtain ⟨n', d', hn', hd', e'⟩ := hy
  have hden : (algebraMap ℚ HField q.den) ≠ 0 := by
    rw [map_natCast]
    exact_mod_cast q.den_nz
  have hq : algebraMap ℚ HField q * (algebraMap ℚ HField q.den) = algebraMap ℚ HField q.num := by
    rw [← map_mul]
    exact congrArg _ (Rat.mul_den_eq_num q)
  have key : (q.den : Base.CompleteRing) * n' * d = (q.num : Base.CompleteRing) * n * d' := by
    apply integerLift_injective
    apply toFrac_injective
    have cn : toFrac (integerLift (q.den : Base.CompleteRing)) = algebraMap ℚ HField q.den := by
      simp only [map_natCast]
    have cz : toFrac (integerLift (q.num : Base.CompleteRing)) = algebraMap ℚ HField q.num := by
      simp only [map_intCast]
    simp only [map_mul]
    rw [cn, cz, ← e, ← e', h, ← hq]
    ring
  have cop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have castn : ∀ (ℓ a : ℕ), (a : MvPolynomial ℕ+ (ZMod ℓ)) = C (a : ZMod ℓ) :=
    fun ℓ a => (map_natCast (C : ZMod ℓ →+* MvPolynomial ℕ+ (ZMod ℓ)) a).symm
  have castz : ∀ (ℓ : ℕ) (a : ℤ), (a : MvPolynomial ℕ+ (ZMod ℓ)) = C (a : ZMod ℓ) :=
    fun ℓ a => (map_intCast (C : ZMod ℓ →+* MvPolynomial ℕ+ (ZMod ℓ)) a).symm
  have den1 : q.den = 1 := by
    by_contra hc
    obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hc
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    have k := congrArg (MvPolynomial.map (Int.castRingHom (ZMod ℓ))) key
    simp only [map_mul, map_natCast, map_intCast] at k
    rw [castn ℓ q.den, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, C_0, zero_mul, zero_mul,
      eq_comm, castz] at k
    have hnum : ((q.num : ℤ) : ZMod ℓ) ≠ 0 := by
      intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      have h1 : ℓ ∣ q.num.natAbs := Int.natCast_dvd.mp h0
      exact hℓ.one_lt.ne' (Nat.eq_one_of_dvd_coprimes cop h1 hdvd)
    exact mul_ne_zero (mul_ne_zero (C_eq_zero.not.mpr hnum) (hn ℓ hℓ)) (hd' ℓ hℓ) k
  have num1 : q.num.natAbs = 1 := by
    by_contra hc
    obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hc
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    have k := congrArg (MvPolynomial.map (Int.castRingHom (ZMod ℓ))) key
    have h0 : ((q.num : ℤ) : ZMod ℓ) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hdvd)
    simp only [map_mul, map_natCast, map_intCast, den1, Nat.cast_one, one_mul] at k
    rw [castz ℓ q.num, h0, C_0, zero_mul, zero_mul] at k
    exact mul_ne_zero (hn' ℓ hℓ) (hd ℓ hℓ) k
  have hqn : (q.num : ℚ) = q := by
    have := Rat.mul_den_eq_num q
    rw [den1, Nat.cast_one, mul_one] at this
    exact this.symm
  rcases Int.natAbs_eq_iff.mp num1 with h1 | h1
  · left; rw [← hqn, h1]; norm_num
  · right; rw [← hqn, h1]; norm_num

end SkewExistenceAyb.Coefficient
