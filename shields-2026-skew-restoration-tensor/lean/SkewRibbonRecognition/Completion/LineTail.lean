-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineTail.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineTail.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineTail.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeck
import SkewRibbonRecognition.BoundaryApp.EndpointProducer
import SkewClassInflation.BoundaryInverse
import SkewClassInflation.CellProfiles
import SkewRibbonRecognition.Cofaces.ChildEquality

/-!
# The tail product of a line finer and boundary reconstruction

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`, the case `g = 1`, the last paragraph but one):
"Dodgson's identity yields `s_{T₊} s_{T₋} = c C_{q_*} - e D_{q_*}` [...].  Connected primality,
with repeated factors retained, identifies their unordered Schur pair.  After rotating the mate if
necessary, the first-row deletion functions match.  The boundary-reconstruction theorem [...] now
gives `V' = V` or `V' = V*`."

For a profile `P` with at least two rows, `tailSchur P` is the Jacobi--Trudi determinant of its
first-row deletion `T₊`, and `tailSchur P.rotate` that of the first-row deletion of its rotation,
whose function is that of the last-row deletion `T₋`.  Both are functions of connected profiles
(`dropFirst`), hence irreducible.

* `LineFinerTail` (`rt:line-negative-deck`, the recovery of the grouped decks, and
  `rt:tail-product`): at a line finer with `gcd(r, Q) = 1` the two tail products agree.
* `profile_eq_of_tail`: equal functions and equal first-row-deletion functions give equal
  profiles, by the boundary-reconstruction theorem (`SkewClassInflation.boundary_reconstruction`).
* `lineFinerCoarse_of_tail`: `LineFinerCoarse`, by unique factorization in `Λ`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

namespace LineTail

variable {n : ℕ}

/-- The first-row deletion of a profile. -/
def dropFirst (P : Profile (n + 1)) : Profile n where
  r i := P.r i.succ
  g j := P.g j.succ
  r_pos i := P.r_pos _
  g_lt_castSucc j := by rw [Fin.succ_castSucc]; exact P.g_lt_castSucc _
  g_lt_succ j := P.g_lt_succ _

theorem dropFirst_beta (P : Profile (n + 1)) :
    (fun i => P.xi i.succ) = (dropFirst P).xi ∧ (fun i => P.zeta i.succ) = (dropFirst P).zeta := by
  apply (dropFirst P).eq_beta_of_equations
  · rw [Fin.succ_last]; exact P.zeta_last
  · intro i; change P.xi i.succ - P.zeta i.succ = P.r i.succ; exact P.xi_sub_zeta _
  · intro j
    change P.xi j.succ.succ - P.zeta j.succ.castSucc = P.g j.succ
    rw [← Fin.succ_castSucc]; exact P.xi_succ_sub_zeta_castSucc _

/-- The Jacobi--Trudi function of the first-row deletion. -/
noncomputable def tailSchur (P : Profile (n + 1)) : Lambda :=
  (Matrix.of fun i j : Fin (n + 1) => hh (P.xi i.succ - P.zeta j.succ)).det

theorem tailSchur_eq (P : Profile (n + 1)) : tailSchur P = (dropFirst P).schur := by
  obtain ⟨hx, hz⟩ := dropFirst_beta P
  unfold tailSchur Profile.schur
  rw [← hx, ← hz]

theorem irreducible_tailSchur (P : Profile (n + 1)) : Irreducible (tailSchur P) := by
  rw [tailSchur_eq]; exact irreducible_schur _ _

/-- The full beta lists of a profile as a beta diagram of the reconstruction library. -/
def toBeta (P : Profile n) : SkewJacobiNegative.BetaDiagram (n + 1) where
  row := P.xi
  col := P.zeta
  row_strictAnti := P.xi_strictAnti
  col_strictAnti := P.zeta_strictAnti
  row_nonempty i := by have := P.xi_sub_zeta i; have := P.r_pos i; omega

theorem toBeta_schur (P : Profile n) : (toBeta P).schur = P.schur := by
  rw [SkewJacobiNegative.BetaDiagram.schur, Profile.schur]
  apply congrArg Matrix.det
  funext i j
  exact (SkewClassInflation.gluing_hh_eq_complete (P.xi i - P.zeta j)).symm

theorem toBeta_tail_schur (P : Profile (n + 1)) :
    (SkewClassInflation.firstRowTail (toBeta P)).schur = tailSchur P := by
  rw [SkewJacobiNegative.BetaDiagram.schur, tailSchur]
  apply congrArg Matrix.det
  funext i j
  exact (SkewClassInflation.gluing_hh_eq_complete (P.xi i.succ - P.zeta j.succ)).symm

theorem toBeta_connected (P : Profile n) : (toBeta P).Connected := by
  refine ⟨Nat.succ_pos n, fun i hi => ?_⟩
  set j : Fin n := ⟨i.val, by omega⟩
  have e1 : (⟨i.val + 1, hi⟩ : Fin (n + 1)) = j.succ := rfl
  have e2 : i = j.castSucc := rfl
  change P.zeta i ≤ P.xi ⟨i.val + 1, hi⟩
  rw [e1, e2]
  have := P.xi_succ_sub_zeta_castSucc j
  omega

/-- **Boundary reconstruction for profiles.**  Equal functions and equal first-row-deletion
functions give equal profiles. -/
theorem profile_eq_of_tail {P P' : Profile (n + 1)} (hs : P.schur = P'.schur)
    (ht : tailSchur P = tailSchur P') : P = P' := by
  obtain ⟨c, hr, hc⟩ := SkewClassInflation.boundary_reconstruction (toBeta P) (toBeta P')
    (toBeta_connected P) (toBeta_connected P') (by rw [toBeta_schur, toBeta_schur, hs])
    (by rw [toBeta_tail_schur, toBeta_tail_schur, ht])
  have hc0 : c = 0 := by
    have := hc (Fin.last _)
    change P.zeta _ = P'.zeta _ + c at this
    rw [P.zeta_last, P'.zeta_last] at this; omega
  subst hc0
  have hx : ∀ i, P.xi i = P'.xi i := fun i => by
    have := hr i; change P.xi i = P'.xi i + 0 at this; simpa using this
  have hz : ∀ i, P.zeta i = P'.zeta i := fun i => by
    have := hc i; change P.zeta i = P'.zeta i + 0 at this; simpa using this
  ext i
  · have h1 := P.xi_sub_zeta i; have h2 := P'.xi_sub_zeta i
    have := hx i; have := hz i
    omega
  · have h1 := P.xi_succ_sub_zeta_castSucc i; have h2 := P'.xi_succ_sub_zeta_castSucc i
    have := hx i.succ; have := hz i.castSucc
    omega

end LineTail

open LineTail

/-- **`rt:line-finer`, `g = 1`: the tail product.**  The negative deck `rt:line-negative-deck`,
algebraic independence of the restored raw letters, connected primality and the positive row degree
recover the grouped source and native decks; Dodgson's identity `rt:tail-product` then gives
equal products `s_{T₊} s_{T₋}` of the first- and last-row deletions.  The last-row deletion is read
as the first-row deletion of the rotated profile. -/
def LineFinerTail : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (η₂ μ : MarkedInner) (V V' : Diagram),
    LineFinerSetting n F H χ ψ η₂ μ V V' → Int.gcd μ.period χ.period = 1 →
    ∀ (k : ℕ) (P P' : Profile (k + 1)), cellProfile V = ⟨k + 1, P⟩ →
      cellProfile V' = ⟨k + 1, P'⟩ →
      tailSchur P * tailSchur P.rotate = tailSchur P' * tailSchur P'.rotate

/-- A diagram whose profile is `P.rotate` is a translate of the rotation of one whose profile
is `P`. -/
theorem translate_rotate_of_profile {V V' : Diagram} (hV : IsConnectedSkew V)
    (hV' : IsConnectedSkew V') {m : ℕ} {P : Profile m} (hP : cellProfile V = ⟨m, P⟩)
    (hP' : cellProfile V' = ⟨m, P.rotate⟩) : ∃ t, V' = translate t (SkewGluing.rotate V) := by
  obtain ⟨u, hu⟩ := hV.exists_translate_cells
  obtain ⟨u', hu'⟩ := hV'.exists_translate_cells
  rw [hP] at hu
  rw [hP'] at hu'
  change V = translate u P.cells at hu
  change V' = translate u' P.rotate.cells at hu'
  refine ⟨u' + ((m : ℤ), P.xi 0 + m - 1) + u, ?_⟩
  rw [hu', Profile.cells_rotate, hu, rotate_translate_eq, SkewGluing.translate_translate,
    SkewGluing.translate_translate]
  congr 1; abel

/-- Two diagrams of one profile are translates. -/
theorem translate_of_profile {V V' : Diagram} (hV : IsConnectedSkew V)
    (hV' : IsConnectedSkew V') {m : ℕ} {P : Profile m} (hP : cellProfile V = ⟨m, P⟩)
    (hP' : cellProfile V' = ⟨m, P⟩) : ∃ t, V' = translate t V := by
  obtain ⟨u, hu⟩ := hV.exists_translate_cells
  obtain ⟨u', hu'⟩ := hV'.exists_translate_cells
  rw [hP] at hu
  rw [hP'] at hu'
  refine ⟨u' + -u, ?_⟩
  rw [hu', hu, SkewGluing.translate_translate]
  congr 1; abel

/-- **`rt:line-finer`, from the tail product**: connected primality identifies the unordered
pair of deletion functions, and boundary reconstruction gives `V' = V` or `V' = V*`. -/
theorem coarse_of_tailInst {V V' : Diagram} (hV : IsConnectedSkew V) (hV' : IsConnectedSkew V')
    (hs : cellSchur V = cellSchur V')
    (hT : ∀ (k : ℕ) (P P' : Profile (k + 1)), cellProfile V = ⟨k + 1, P⟩ →
      cellProfile V' = ⟨k + 1, P'⟩ →
      tailSchur P * tailSchur P.rotate = tailSchur P' * tailSchur P'.rotate) :
    (∃ t, V' = SkewGluing.translate t V) ∨
      ∃ t, V' = SkewGluing.translate t (SkewGluing.rotate V) := by
  have hrows := numRows_eq_of_cellSchur_eq hV hV' hs
  have h1 := (cellProfile_spec hV).1
  have h2 := (cellProfile_spec hV').1
  obtain ⟨⟨m, P⟩, hcp⟩ : ∃ X, cellProfile V = X := ⟨_, rfl⟩
  obtain ⟨⟨m', P'⟩, hcp'⟩ : ∃ X, cellProfile V' = X := ⟨_, rfl⟩
  rw [hcp] at h1
  rw [hcp'] at h2
  change m + 1 = numRows V at h1
  change m' + 1 = numRows V' at h2
  have hmm : m' = m := by omega
  subst m'
  have hsP : P.schur = P'.schur := by
    rw [cellSchur_of_isConnectedSkew hV, cellSchur_of_isConnectedSkew hV', hcp, hcp'] at hs
    exact hs
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- one row: a row is determined by its function
    have hrow : IsRowDiagram V := isRowDiagram_of_numRows_eq_one (by omega)
    obtain ⟨v, hv⟩ := eq_translate_of_line hV hV' hs.symm (Or.inl hrow)
    exact Or.inl ⟨v, hv⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have htail := hT k P P' hcp hcp'
  have hp := (irreducible_tailSchur P).prime
  have hdvd : tailSchur P ∣ tailSchur P' * tailSchur P'.rotate := ⟨_, htail.symm⟩
  rcases hp.dvd_or_dvd hdvd with hd | hd
  · have ha := (irreducible_tailSchur P).associated_of_dvd (irreducible_tailSchur P') hd
    have he : tailSchur P = tailSchur P' := by
      rw [tailSchur_eq, tailSchur_eq, ← cellSchur_cells, ← cellSchur_cells]
      rw [tailSchur_eq, tailSchur_eq, ← cellSchur_cells, ← cellSchur_cells] at ha
      exact cellSchur_eq_of_associated' (Profile.isConnectedSkew_cells _).1
        (Profile.isConnectedSkew_cells _).1 ha
    have := profile_eq_of_tail hsP he
    subst this
    exact Or.inl (translate_of_profile hV hV' hcp hcp')
  · have ha := (irreducible_tailSchur P).associated_of_dvd (irreducible_tailSchur P'.rotate) hd
    have he : tailSchur P = tailSchur P'.rotate := by
      rw [tailSchur_eq, tailSchur_eq, ← cellSchur_cells, ← cellSchur_cells]
      rw [tailSchur_eq, tailSchur_eq, ← cellSchur_cells, ← cellSchur_cells] at ha
      exact cellSchur_eq_of_associated' (Profile.isConnectedSkew_cells _).1
        (Profile.isConnectedSkew_cells _).1 ha
    have hsR : P.schur = P'.rotate.schur := by rw [Profile.schur_rotate]; exact hsP
    have := profile_eq_of_tail hsR he
    have hrr : P'.rotate.rotate = P' := Profile.rotate_rotate P'
    rw [← hrr, ← this] at hcp'
    exact Or.inr (translate_rotate_of_profile hV hV' hcp hcp')

/-- **`LineFinerCoarse`**, from the tail product. -/
theorem lineFinerCoarse_of_tail (hT : LineFinerTail) : LineFinerCoarse := by
  intro n F H χ ψ η₂ μ V V' hset hg
  have hset' := hset
  obtain ⟨-, -, -, -, -, hVmin, hV'min, hs, -, -, -⟩ := hset'
  exact coarse_of_tailInst hVmin.1.1 hV'min.1.1 hs fun k P P' hP hP' =>
    hT n F H χ ψ η₂ μ V V' hset hg k P P' hP hP'

/-- **`LineFinerDeck`**, from the tail product. -/
theorem lineFinerDeck_of_tail (hT : LineFinerTail) : LineFinerDeck :=
  lineFinerDeck_of_coarse (lineFinerCoarse_of_tail hT)

end SkewRibbonRecognition
