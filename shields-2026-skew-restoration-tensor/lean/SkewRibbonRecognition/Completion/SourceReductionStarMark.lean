-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionStarMark.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionStarMark.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionStarMark.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionStarWronskian
import SkewRibbonRecognition.Completion.SourceReductionJTSigns
import SkewRibbonRecognition.Completion.SourceReductionJTBorder
import SkewRibbonRecognition.Completion.SourceReductionEndInverse
import SkewRibbonRecognition.Cofaces.LandingSupport
import SkewRibbonRecognition.Completion.SourceReductionBridgeENonzero

/-!
# The Wronskian identity of the local mark

Formalizes `rt:mark-wronskian` of `shields-2026-skew-ribbon-recognition.tex` (proof of
`rt:principal-star`).  Write `B = det JT(B₊, C₊)` and `A = det JT(B₊ ∪ {s}, C₊ ∪ {t})` in `Λ`, the
mark lists being the marked cuts of the finer, and `ε = (-1)^{α_s + α_t}`.  Let `v` be the largest
row label, so that the only entry of the bordered matrix carrying the letter `h_v` sits at the row
labeled `v` and the column labeled `0`.  Then in the fraction field of `Λ`
```
B ∂_{h_v}A - A ∂_{h_v}B = ε B² L_W R_W,
```
with `L_W = (V₀)_v`, `R_W = (U₀)_0` the coordinates of the full one-port null row and column of the
bordered matrix at those labels (`markLW`, `markRW`).  A selected endpoint (`s = v`, respectively
`t = 0`) makes the coordinate `1` (`markLW_selected`, `markRW_selected`); an unselected one is the
native one-port value `onePortL`, `onePortU` (`markLW_native`, `markRW_native`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section mark

variable {Bp Cp : Finset ℤ} (hc : Bp.card = Cp.card) (s t : ℤ)

/-- The row labels of the one-bordered matrix: the marked rows `B₊`, then the port `s`. -/
noncomputable def markRowLab : Fin Bp.card ⊕ Unit → ℤ :=
  Sum.elim (fun i => Bp.orderEmbOfFin rfl i) (fun _ => s)

/-- The column labels of the one-bordered matrix: the marked columns `C₊`, then the port `t`. -/
noncomputable def markColLab : Fin Bp.card ⊕ Unit → ℤ :=
  Sum.elim (fun j => Cp.orderEmbOfFin hc.symm j) (fun _ => t)

/-- The one-bordered matrix over `Λ`, port last: `[[JT(B₊,C₊), (h_{b-t})], [(h_{s-c}), h_{s-t}]]`. -/
noncomputable def markMat : Matrix (Fin Bp.card ⊕ Unit) (Fin Bp.card ⊕ Unit) Lambda :=
  jtBorder hh Bp Cp rfl hc.symm s t

theorem markMat_apply (a b : Fin Bp.card ⊕ Unit) :
    markMat hc s t a b = hh (markRowLab (Bp := Bp) s a - markColLab hc t b) := by
  rcases a with a | a <;> rcases b with b | b <;> simp [markMat, jtBorder, markRowLab, markColLab]

variable {s t}

/-- Moving the letter `h_v` in the one-bordered matrix moves exactly the entry at the row labeled
`v` and the column labeled `0`. -/
theorem markMat_map_dh (v : ℕ+) (hs : s ∉ Bp) (ht : t ∉ Cp)
    (hrow : ∀ a, markRowLab (Bp := Bp) s a ≤ v) (hcol : ∀ b, 0 ≤ markColLab hc t b)
    (p q : Fin Bp.card ⊕ Unit) (hp : markRowLab (Bp := Bp) s p = v) (hq : markColLab hc t q = 0) :
    (markMat hc s t).map (dh v) = Matrix.single p q 1 := by
  have hri : Function.Injective (markRowLab (Bp := Bp) s) := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl ((Bp.orderEmbOfFin rfl).injective h)
    · have h' : Bp.orderEmbOfFin rfl a = s := h
      exact absurd (h' ▸ Bp.orderEmbOfFin_mem rfl a) hs
    · have h' : Bp.orderEmbOfFin rfl b = s := h.symm
      exact absurd (h' ▸ Bp.orderEmbOfFin_mem rfl b) hs
    · rfl
  have hci : Function.Injective (markColLab hc t) := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl ((Cp.orderEmbOfFin hc.symm).injective h)
    · have h' : Cp.orderEmbOfFin hc.symm a = t := h
      exact absurd (h' ▸ Cp.orderEmbOfFin_mem hc.symm a) ht
    · have h' : Cp.orderEmbOfFin hc.symm b = t := h.symm
      exact absurd (h' ▸ Cp.orderEmbOfFin_mem hc.symm b) ht
    · rfl
  ext a b
  rw [Matrix.map_apply, markMat_apply, dh_hh, Matrix.single_apply]
  by_cases h : markRowLab (Bp := Bp) s a - markColLab hc t b = v
  · have h1 := hrow a
    have h2 := hcol b
    have ha : markRowLab (Bp := Bp) s a = v := by omega
    have hb : markColLab hc t b = 0 := by omega
    rw [if_pos h, if_pos ⟨hri (ha.trans hp.symm) |>.symm, hci (hb.trans hq.symm) |>.symm⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨rfl, rfl⟩
    exact h (by rw [hp, hq]; ring)

/-- The insertion sign `ε = (-1)^{α_s + α_t}` of the one-bordered matrix. -/
noncomputable def markSign (Bp Cp : Finset ℤ) (s t : ℤ) : Lambda :=
  (-1) ^ ((Bp.filter (· < s)).card + (Cp.filter (· < t)).card)

theorem markSign_sq (Bp Cp : Finset ℤ) (s t : ℤ) : markSign Bp Cp s t * markSign Bp Cp s t = 1 := by
  unfold markSign
  rw [← mul_pow]; simp

/-- The determinant of the one-bordered matrix is `ε A`. -/
theorem det_markMat (hs : s ∉ Bp) (ht : t ∉ Cp) :
    (markMat hc s t).det = markSign Bp Cp s t * jtDet hh (insert s Bp) (insert t Cp) := by
  have hs1 : (insert s Bp).card = Bp.card + 1 := Finset.card_insert_of_notMem hs
  have hs2 : (insert t Cp).card = Bp.card + 1 := by
    rw [Finset.card_insert_of_notMem ht, hc]
  obtain ⟨p, q, hp1, hq1, -, -, hdet⟩ := det_jtBorder hh (I := Bp) (C := Cp) rfl hc.symm hs1
    hs2
  have hp := pos_eq_card_lt rfl hs1 p hp1
  have hq := pos_eq_card_lt hc.symm (by rw [Finset.card_insert_of_notMem ht, hc]) q hq1
  unfold markMat markSign
  rw [hdet, hp, hq, pow_add, jtDet_eq hh (k := Bp.card + 1) hs1
    (by rw [Finset.card_insert_of_notMem ht, hc])]

/-- The derivation `∂_{h_v}` kills the sign `ε`. -/
theorem dh_markSign (v : ℕ+) (n : ℕ) : dh v ((-1 : Lambda) ^ n) = 0 := by
  have := (dh v).leibniz_pow (-1 : Lambda) n
  rw [(dh v).map_neg, (dh v).map_one_eq_zero] at this
  simpa using this

/-- The left one-port coordinate `L_W = (V₀)_p` of the one-bordered matrix over `Λ`'s fraction
field. -/
noncomputable def markLW (p : Fin Bp.card ⊕ Unit) : FractionRing Lambda :=
  borderV (jtMat hΛ Bp Cp rfl hc.symm)
    (Matrix.of fun (_ : Unit) (j : Fin Bp.card) => hΛ (s - Cp.orderEmbOfFin hc.symm j)) () p

/-- The right one-port coordinate `R_W = (U₀)_q` of the one-bordered matrix. -/
noncomputable def markRW (q : Fin Bp.card ⊕ Unit) : FractionRing Lambda :=
  borderU (jtMat hΛ Bp Cp rfl hc.symm)
    (Matrix.of fun (i : Fin Bp.card) (_ : Unit) => hΛ (Bp.orderEmbOfFin rfl i - t)) q ()

/-- A selected row endpoint (`s = v`): `L_W = 1`. -/
theorem markLW_selected : markLW hc (s := s) (Sum.inr ()) = 1 := by
  simp [markLW, borderV]

/-- A native row endpoint: `L_W` is the native one-port value `onePortL`. -/
theorem markLW_native (a : Fin Bp.card) : markLW hc (s := s) (Sum.inl a) = onePortL hΛ hc s a := by
  simp [markLW, borderV, onePortL, Matrix.mul_apply]

/-- A selected column endpoint (`t = 0`): `R_W = 1`. -/
theorem markRW_selected : markRW hc (t := t) (Sum.inr ()) = 1 := by
  simp [markRW, borderU]

/-- A native column endpoint: `R_W` is the native one-port value `onePortU`. -/
theorem markRW_native (a : Fin Bp.card) : markRW hc (t := t) (Sum.inl a) = onePortU hΛ hc t a := by
  simp [markRW, borderU, onePortU, Matrix.mul_apply]

/-- **`rt:mark-wronskian`.**  `B ∂_{h_v}A - A ∂_{h_v}B = ε B² L_W R_W`. -/
theorem mark_wronskian (v : ℕ+) (hs : s ∉ Bp) (ht : t ∉ Cp)
    (hrow : ∀ a, markRowLab (Bp := Bp) s a ≤ v) (hcol : ∀ b, 0 ≤ markColLab hc t b)
    (p q : Fin Bp.card ⊕ Unit) (hp : markRowLab (Bp := Bp) s p = v)
    (hq : markColLab hc t q = 0) (hB : jtDet hΛ Bp Cp ≠ 0) :
    algebraMap Lambda (FractionRing Lambda) (jtDet hh Bp Cp) *
          algebraMap Lambda (FractionRing Lambda)
            (dh v (jtDet hh (insert s Bp) (insert t Cp))) -
        algebraMap Lambda (FractionRing Lambda) (jtDet hh (insert s Bp) (insert t Cp)) *
          algebraMap Lambda (FractionRing Lambda) (dh v (jtDet hh Bp Cp)) =
      algebraMap Lambda (FractionRing Lambda) (markSign Bp Cp s t) *
        algebraMap Lambda (FractionRing Lambda) (jtDet hh Bp Cp) ^ 2 *
          markLW hc (s := s) p * markRW hc (t := t) q := by
  set N : Matrix (Fin Bp.card) (Fin Bp.card) Lambda :=
    Matrix.of fun i j => hh (Bp.orderEmbOfFin rfl i - Cp.orderEmbOfFin hc.symm j) with hNdef
  set u : Matrix (Fin Bp.card) Unit Lambda :=
    Matrix.of fun i _ => hh (Bp.orderEmbOfFin rfl i - t) with hudef
  set l : Matrix Unit (Fin Bp.card) Lambda :=
    Matrix.of fun _ j => hh (s - Cp.orderEmbOfFin hc.symm j) with hldef
  set d : Matrix Unit Unit Lambda := Matrix.of fun _ _ => hh (s - t) with hddef
  have hM : markMat hc s t = fromBlocks N u l d := rfl
  have hNK : N.map (algebraMap Lambda (FractionRing Lambda)) = jtMat hΛ Bp Cp rfl hc.symm := by
    ext i j; simp [hNdef, jtMat, hΛ]
  have huK : u.map (algebraMap Lambda (FractionRing Lambda)) =
      Matrix.of fun (i : Fin Bp.card) (_ : Unit) => hΛ (Bp.orderEmbOfFin rfl i - t) := by
    ext i j; simp [hudef, hΛ]
  have hlK : l.map (algebraMap Lambda (FractionRing Lambda)) =
      Matrix.of fun (_ : Unit) (j : Fin Bp.card) => hΛ (s - Cp.orderEmbOfFin hc.symm j) := by
    ext i j; simp [hldef, hΛ]
  have hNdet : N.det = jtDet hh Bp Cp := by
    rw [jtDet_eq hh (k := Bp.card) rfl hc.symm]; rfl
  have hunit : IsUnit ((N.map (algebraMap Lambda (FractionRing Lambda))).det) := by
    rw [hNK, det_jtMat]; exact isUnit_iff_ne_zero.2 hB
  have h1 := bordered_wronskian (K := FractionRing Lambda) (dh v) N u l d hunit p q
    (by rw [← hM]; exact markMat_map_dh hc v hs ht hrow hcol p q hp hq)
  rw [hNK, huK, hlK] at h1
  rw [← hM, det_markMat hc hs ht, hNdet] at h1
  have hder : dh v (markSign Bp Cp s t * jtDet hh (insert s Bp) (insert t Cp)) =
      markSign Bp Cp s t * dh v (jtDet hh (insert s Bp) (insert t Cp)) := by
    unfold markSign
    rw [Derivation.leibniz, dh_markSign v, smul_eq_mul, smul_eq_mul]; ring
  rw [hder] at h1
  unfold markLW markRW
  have hε := congrArg (algebraMap Lambda (FractionRing Lambda)) (markSign_sq Bp Cp s t)
  rw [map_mul, map_one] at hε
  simp only [map_mul] at h1
  set e := algebraMap Lambda (FractionRing Lambda) (markSign Bp Cp s t)
  set A := algebraMap Lambda (FractionRing Lambda) (jtDet hh (insert s Bp) (insert t Cp))
  set B := algebraMap Lambda (FractionRing Lambda) (jtDet hh Bp Cp)
  set dA := algebraMap Lambda (FractionRing Lambda) (dh v (jtDet hh (insert s Bp) (insert t Cp)))
  set dB := algebraMap Lambda (FractionRing Lambda) (dh v (jtDet hh Bp Cp))
  set X := borderV (jtMat hΛ Bp Cp rfl hc.symm)
    (Matrix.of fun (_ : Unit) (j : Fin Bp.card) => hΛ (s - Cp.orderEmbOfFin hc.symm j)) () p
  set Y := borderU (jtMat hΛ Bp Cp rfl hc.symm)
    (Matrix.of fun (i : Fin Bp.card) (_ : Unit) => hΛ (Bp.orderEmbOfFin rfl i - t)) q ()
  linear_combination e * h1 - (B * dA - A * dB) * hε

/-- **`A` and `B` are affine in `h_v`**, and the Wronskian `𝒲 = B ∂A - A ∂B` omits `h_v`
(`rt:mark-wronskian`: "Both `A, B` are affine in `h_v`, so `𝒲` omits `h_v`"). -/
theorem mark_affine (v : ℕ+) (hs : s ∉ Bp) (ht : t ∉ Cp)
    (hrow : ∀ a, markRowLab (Bp := Bp) s a ≤ v) (hcol : ∀ b, 0 ≤ markColLab hc t b)
    (p q : Fin Bp.card ⊕ Unit) (hp : markRowLab (Bp := Bp) s p = v)
    (hq : markColLab hc t q = 0) :
    dh v (dh v (jtDet hh (insert s Bp) (insert t Cp))) = 0 ∧ dh v (dh v (jtDet hh Bp Cp)) = 0 ∧
      dh v (jtDet hh Bp Cp * dh v (jtDet hh (insert s Bp) (insert t Cp)) -
        jtDet hh (insert s Bp) (insert t Cp) * dh v (jtDet hh Bp Cp)) = 0 := by
  have hMD := markMat_map_dh hc v hs ht hrow hcol p q hp hq
  have hA : dh v (dh v (jtDet hh (insert s Bp) (insert t Cp))) = 0 := by
    have h1 := derivation_derivation_det_single (dh v) _ p q hMD
    rw [det_markMat hc hs ht] at h1
    have hder : ∀ x : Lambda, dh v (markSign Bp Cp s t * x) = markSign Bp Cp s t * dh v x := by
      intro x
      unfold markSign
      rw [Derivation.leibniz, dh_markSign v, smul_eq_mul, smul_eq_mul]; ring
    rw [hder, hder] at h1
    have h2 := congrArg (markSign Bp Cp s t * ·) h1
    simp only [← mul_assoc, markSign_sq, one_mul, mul_zero] at h2
    exact h2
  have hB : dh v (dh v (jtDet hh Bp Cp)) = 0 := by
    set N : Matrix (Fin Bp.card) (Fin Bp.card) Lambda :=
      Matrix.of fun i j => hh (Bp.orderEmbOfFin rfl i - Cp.orderEmbOfFin hc.symm j) with hNdef
    have hNdet : N.det = jtDet hh Bp Cp := by
      rw [jtDet_eq hh (k := Bp.card) rfl hc.symm]; rfl
    have hNmap : ∀ i j, N.map (dh v) i j = (markMat hc s t).map (dh v) (Sum.inl i) (Sum.inl j) := by
      intro i j; simp [hNdef, markMat, jtBorder]
    rw [← hNdet]
    rcases p with p' | ⟨⟩ <;> rcases q with q' | ⟨⟩
    · refine derivation_derivation_det_single (dh v) N p' q' ?_
      ext i j
      rw [hNmap, hMD]; simp [Matrix.single_apply]
    all_goals
      rw [derivation_det_zero (dh v) N (by ext i j; rw [hNmap, hMD]; simp [Matrix.single_apply]),
        map_zero]
  exact ⟨hA, hB, wronskian_constant (dh v) _ _ hA hB⟩

/-- The Wronskian `𝒲 = B ∂A - A ∂B` is not divisible by a prime `A` that divides neither `B` nor
`∂A` (`rt:mark-wronskian`, the reduction `𝒲 ≡ B ∂A (mod A)`). -/
theorem not_dvd_wronskian {Λ' : Type*} [CommRing Λ'] {A B dA dB : Λ'} (hA : Prime A)
    (hB : ¬ A ∣ B) (hdA : ¬ A ∣ dA) : ¬ A ∣ B * dA - A * dB := by
  intro h
  have h2 : A ∣ B * dA := by
    have := dvd_add h (dvd_mul_right A dB)
    rwa [sub_add_cancel] at this
  rcases hA.dvd_or_dvd h2 with h3 | h3
  · exact hB h3
  · exact hdA h3

end mark

/-! ### The ordinary finer -/

section ordinaryMark

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

/-- The width of an ordinary finer, as a positive natural number. -/
noncomputable def ordWidth : ℕ+ :=
  ⟨μ.width, by have := (ordinary_phases hl hc hph hW).1; have := (ordinary_phases hl hc hph hW).2.1;
               omega⟩

/-- **`rt:mark-wronskian` at an ordinary finer.**  For the marked cuts `B₊ = cutBp μ`,
`C₊ = cutCp μ t` of the finer, with `v` the finer width:
`B ∂_{h_v}A - A ∂_{h_v}B = ε B² L_W R_W` in the fraction field of `Λ`, where `L_W`, `R_W` are the
coordinates of the full one-port null row and column at the labels `v` and `0`; moreover `A`, `B`
are affine in `h_v` and the Wronskian is constant along `∂_{h_v}`. -/
theorem ordinary_mark_wronskian :
    ∃ p q : Fin (cutBp μ).card ⊕ Unit,
      markRowLab (Bp := cutBp μ) s p = μ.width ∧
      markColLab (ordinaryNativeData hl hc hph hW).hcp t q = 0 ∧
      algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBp μ) (cutCp μ t)) *
            algebraMap Lambda (FractionRing Lambda)
              (dh (ordWidth hl hc hph hW)
                (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) -
          algebraMap Lambda (FractionRing Lambda)
              (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))) *
            algebraMap Lambda (FractionRing Lambda)
              (dh (ordWidth hl hc hph hW) (jtDet hh (cutBp μ) (cutCp μ t))) =
        algebraMap Lambda (FractionRing Lambda) (markSign (cutBp μ) (cutCp μ t) s t) *
          algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBp μ) (cutCp μ t)) ^ 2 *
            markLW (ordinaryNativeData hl hc hph hW).hcp (s := s) p *
              markRW (ordinaryNativeData hl hc hph hW).hcp (t := t) q ∧
      dh (ordWidth hl hc hph hW) (dh (ordWidth hl hc hph hW)
          (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) = 0 ∧
        dh (ordWidth hl hc hph hW) (dh (ordWidth hl hc hph hW) (jtDet hh (cutBp μ) (cutCp μ t))) = 0 ∧
        dh (ordWidth hl hc hph hW)
          (jtDet hh (cutBp μ) (cutCp μ t) *
              dh (ordWidth hl hc hph hW) (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))) -
            jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)) *
              dh (ordWidth hl hc hph hW) (jtDet hh (cutBp μ) (cutCp μ t))) = 0 := by
  have hE := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hX1, hY1, -, -⟩ := ordinary_slots hl hc hph hW
  obtain ⟨-, -, hXv, -⟩ := ordinary_ends hl hc hph hW
  have hd := ordinaryNativeData hl hc hph hW
  have hsB : s ∉ cutBp μ := fun hm => by
    have := ((mem_betaX_iff_Xw hE s).1 (Finset.mem_filter.1 hm).1).2.2; omega
  have htC : t ∉ cutCp μ t := fun hm => (Finset.mem_filter.1 hm).2.2 rfl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrow : ∀ a, markRowLab (Bp := cutBp μ) s a ≤ ((ordWidth hl hc hph hW : ℕ+) : ℤ) := by
    rintro (a | a)
    · have := (Finset.mem_filter.1 ((cutBp μ).orderEmbOfFin_mem rfl a)).2
      simpa [markRowLab, ordWidth] using this
    · simpa [markRowLab, ordWidth] using hsv
  have hcol : ∀ b, 0 ≤ markColLab hd.hcp t b := by
    rintro (b | b)
    · have := (Finset.mem_filter.1 ((cutCp μ t).orderEmbOfFin_mem hd.hcp.symm b)).1
      simpa [markColLab] using ((mem_betaY_iff_Yw hE _).1 this).1
    · simpa [markColLab] using ht0
  have hp : ∃ p, markRowLab (Bp := cutBp μ) s p = μ.width := by
    by_cases hsv' : s = μ.width
    · exact ⟨Sum.inr (), by simp [markRowLab, hsv']⟩
    · have hm : (μ.width : ℤ) ∈ cutBp μ :=
        Finset.mem_filter.2 ⟨(mem_betaX_iff_Xw hE _).2 ⟨by omega, by omega, hXv (by omega)⟩, le_rfl⟩
      have : (μ.width : ℤ) ∈ Set.range ((cutBp μ).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hm
      obtain ⟨a, ha⟩ := this
      exact ⟨Sum.inl a, ha⟩
  have hq : ∃ q, markColLab hd.hcp t q = 0 := by
    by_cases ht' : t = 0
    · exact ⟨Sum.inr (), by simp [markColLab, ht']⟩
    · have hm : (0 : ℤ) ∈ cutCp μ t :=
        Finset.mem_filter.2 ⟨(mem_betaY_iff_Yw hE _).2 ⟨le_rfl, by omega, by simp [Yw_zero]⟩,
          by omega, fun h => ht' h.symm⟩
      have : (0 : ℤ) ∈ Set.range ((cutCp μ t).orderEmbOfFin hd.hcp.symm) := by
        rw [Finset.range_orderEmbOfFin]; exact hm
      obtain ⟨a, ha⟩ := this
      exact ⟨Sum.inl a, ha⟩
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  exact ⟨p, q, hp, hq, mark_wronskian hd.hcp _ hsB htC hrow hcol p q hp hq
    (ordinary_B_ne_zero hl hc hph hW), mark_affine hd.hcp _ hsB htC hrow hcol p q hp hq⟩

end ordinaryMark

end SkewRibbonRecognition
