/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyBorderFirst.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyBorderVec
import SkewRestorationClock.Grid.BorderParent

/-!
# The first border of a mate as a `BorderHeads`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`, `eq:free-first`), with the first border `Z_1` of
`Grid.forward_border_agree` and the child board of `Grid.turned_next_agree`.

* `cut_of_bal`: a padded inverse whose selection below `a` has equally many rows and columns has the
  cut `L x z = 0` for `x < a ≤ z`;
* `borderHeads_first`: the first border board `Z_1` (window `[0, e_0]`, selections of
  `border_board_sel`), the mate board (the proper padded inverse of the parent) and the child board
  (the turn of the child of the occurrence `0`, selection shifted by `a_1`) form a `BorderHeads` with
  `t = a_1 - 1` and `s` the span of the occurrence.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Ribbon
  SkewRestorationClock.Domino SkewRestorationClock.Grid Matrix PowerSeries MvPolynomial

theorem cnt_eq_filter {m : ℕ} (S : Finset (Fin (m + 1))) (T : Finset ℕ) {x : ℕ} (hx : x ≤ m)
    (h : ∀ c, c ≤ x → ((∃ hc : c < m + 1, (⟨c, hc⟩ : Fin (m + 1)) ∈ S) ↔ c ∈ T)) :
    cnt S x = (T.filter (· ≤ x)).card := by
  unfold cnt
  refine Finset.card_bij (fun a _ => (a : ℕ)) (fun a ha => ?_) (fun a _ b _ hab => Fin.ext hab)
    (fun c hc => ?_)
  · rw [Finset.mem_filter] at ha ⊢
    exact ⟨(h a ha.2).1 ⟨a.2, ha.1⟩, ha.2⟩
  · rw [Finset.mem_filter] at hc
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨hcm, hcS⟩ := (h c hc2).2 hc1
    exact ⟨⟨c, hcm⟩, Finset.mem_filter.mpr ⟨hcS, hc2⟩, rfl⟩

/-- **A balanced prefix selection gives a cut.** -/
theorem cut_of_bal {m a : ℕ} (ha : 1 ≤ a) (ham : a ≤ m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {Pr Pc : Finset ℕ}
    (hC : ∀ c, c < a → ((∃ hc : c < m + 1, (⟨c, hc⟩ : Fin (m + 1)) ∈ C) ↔ c ∈ Pc))
    (hI : ∀ c, c < a → ((∃ hc : c < m + 1, (⟨c, hc⟩ : Fin (m + 1)) ∈ I) ↔ c ∈ Pr))
    (hbal : Bal Pr Pc a) (x z : Fin (m + 1)) (hx : (x : ℕ) ≤ a - 1) (hz : a - 1 < (z : ℕ)) :
    L x z = 0 := by
  have hcnt : cnt I (a - 1) = cnt C (a - 1) := by
    rw [cnt_eq_filter I Pr (by omega) (fun c hc => hI c (by omega)),
      cnt_eq_filter C Pc (by omega) (fun c hc => hC c (by omega))]
    have e : ∀ S : Finset ℕ, S.filter (· ≤ a - 1) = below S a := fun S => by
      unfold below; congr 1; funext c; apply propext; omega
    rw [e, e]; exact hbal
  exact L_cut_zero hL (fun i c h => Domino.mulMat_lower jtSeries i c h) hcnt hx hz

theorem mem_map_rev {n : ℕ} {S : Finset (Fin n)} {x : Fin n} :
    x ∈ S.map Fin.revPerm.toEmbedding ↔ x.rev ∈ S := by
  constructor
  · rintro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    simpa [Fin.revPerm] using ha
  · intro h
    exact Finset.mem_map.mpr ⟨x.rev, h, by simp [Fin.revPerm]⟩

/-- **The first border of a mate as a `BorderHeads`.** -/
theorem borderHeads_first {f : Lambda} {s : ℕ} (D : MateData f s) (hs : 0 < s) (hr : 1 ≤ D.r)
    (ha0 : D.a 0 = 0) (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε : ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e 0 = ((ε : ℤ) : Lambda) * f)
    {Pr Pc : Finset ℕ} (hQr : ∀ ρ < D.a 1, ρ ∈ D.Qr ↔ ρ ∈ Pr)
    (hQc : ∀ c < D.a 1, c ∈ D.Qc ↔ c ∈ Pc)
    (hPc0 : 0 ∉ Pc) (hcardP : Pr.card = Pc.card) (hbal : Bal Pr Pc (D.a 1))
    (hP : bd toep Pr Pc ≠ 0)
    {mH : ℕ} {LH : Matrix (Fin (mH + 1)) (Fin (mH + 1)) LambdaField}
    {CH IH : Finset (Fin (mH + 1))} (hH : IsPaddedInverse (mulMat mH jtSeries) LH CH IH)
    (hCH : ∀ c, c ∈ posSet CH ↔ c ∈ Pc) (hIH : ∀ ρ, ρ ∈ posSet IH ↔ ρ ∈ Pr)
    (hn : D.a 1 ≤ mH + 1) :
    ∃ (B : BorderHeads jtSeries (D.e 0) (mH + 1) (D.a 1 - 1) s)
      (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      B.L = LH ∧
      (∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ B.CZ ↔
        x ∈ window D.Qc 0 (D.e 0 + 1)) ∧
      (∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ B.IZ ↔
        x ∈ window D.Qr 0 (D.e 0 + 1)) ∧
      IsChildBoard D 0 LY CY IY ∧ B.Y = antiT LY := by
  classical
  have hea : D.e 0 = D.a 1 + s := by
    have := D.e_eq 0 (by omega); rwa [zero_add] at this
  have hlt1 : D.a 1 < D.e 0 := by omega
  have hapos : 0 < D.a 1 := by
    have h := D.data.a_lt (i := 0) (j := 1) (by omega) hr
    omega
  obtain ⟨LZ, CZ, IZ, hZ, hCZ, hIZ, -⟩ :=
    forward_border_agree D hs hr ha0 hQr hQc hPc0 hcardP hbal hP hH hCH hIH hn
  have hCZ' : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ CZ ↔
      D.a 0 + x ∈ window D.Qc (D.a 0) (D.e 0 + 1) := fun x hx => by rw [ha0, zero_add]; exact hCZ x hx
  have hIZ' : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ IZ ↔
      D.a 0 + x ∈ window D.Qr (D.a 0) (D.e 0 + 1) := fun x hx => by rw [ha0, zero_add]; exact hIZ x hx
  obtain ⟨LY, CY, IY, hChild, -⟩ := turned_next_agree D hs (i := 0) hr hd hε
    (m := D.e 0) (by rw [ha0]; omega) hZ hCZ' hIZ'
  have hei : D.e 0 ∉ D.Qr := D.data.e_not_mem 0 (by omega)
  -- selections below `a 1`
  have hmemC : ∀ c, c < D.a 1 → ((∃ hc : c < D.e 0 + 1, (⟨c, hc⟩ : Fin (D.e 0 + 1)) ∈ CZ) ↔ c ∈ Pc) := by
    intro c hc
    constructor
    · rintro ⟨hx, hm⟩
      have := (hCZ c hx).1 hm
      simp only [window, above, Finset.mem_filter] at this
      exact (hQc c hc).1 this.1.1
    · intro h
      refine ⟨by omega, (hCZ c (by omega)).2 ?_⟩
      simp only [window, above, Finset.mem_filter]
      exact ⟨⟨(hQc c hc).2 h, Nat.zero_le _⟩, by omega⟩
  have hmemR : ∀ c, c < D.a 1 → ((∃ hc : c < D.e 0 + 1, (⟨c, hc⟩ : Fin (D.e 0 + 1)) ∈ IZ) ↔ c ∈ Pr) := by
    intro c hc
    constructor
    · rintro ⟨hx, hm⟩
      have := (hIZ c hx).1 hm
      simp only [window, above, Finset.mem_filter] at this
      exact (hQr c hc).1 this.1.1
    · intro h
      refine ⟨by omega, (hIZ c (by omega)).2 ?_⟩
      simp only [window, above, Finset.mem_filter]
      exact ⟨⟨(hQr c hc).2 h, Nat.zero_le _⟩, by omega⟩
  have hcutZ : ∀ x z : Fin (D.e 0 + 1), (x : ℕ) ≤ D.a 1 - 1 → D.a 1 - 1 < (z : ℕ) → LZ x z = 0 :=
    cut_of_bal hapos (by omega) hZ hmemC hmemR hbal
  have hcutL : ∀ x z : Fin (mH + 1), (x : ℕ) ≤ D.a 1 - 1 → D.a 1 - 1 < (z : ℕ) → LH x z = 0 :=
    cut_of_bal hapos hn hH (fun c _ => hCH c) (fun c _ => hIH c) hbal
  have hlY : Fin.last s ∉ IY := by
    intro h
    have := (hChild.2.2 s (by omega)).1 h
    simp only [window, above, Finset.mem_filter] at this
    exact hei (by rw [hea]; exact this.1.1)
  have hY : IsPaddedInverse (toep (s + 1) jtSeries) (antiT LY) (IY.map Fin.revPerm.toEmbedding)
      (CY.map Fin.revPerm.toEmbedding) := by
    have := isPaddedInverse_antiT hChild.1
    rwa [← toep_eq_mulMat_gen] at this
  refine ⟨{ Z := LZ, CZ := CZ, IZ := IZ, hZ := by rwa [toep_eq_mulMat_gen]
            h0Z := ?_, hlZ := ?_, L := LH, C := CH, I := IH, hL := by rwa [toep_eq_mulMat_gen]
            h0 := ?_, ht := by omega, htn := by omega, hcutZ := hcutZ, hcutL := hcutL
            hC := ?_, hI := ?_, Y := antiT LY, CY := IY.map Fin.revPerm.toEmbedding,
            IY := CY.map Fin.revPerm.toEmbedding, hY := hY, h0Y := ?_, hs := by omega,
            hcutT := ?_, hCY := ?_, hIY := ?_ }, LY, CY, IY, rfl, hCZ, hIZ, hChild, rfl⟩
  · intro h
    have := (hCZ 0 (by omega)).1 h
    simp only [window, above, Finset.mem_filter] at this
    exact hPc0 ((hQc 0 hapos).1 this.1.1)
  · intro h
    have := (hIZ (D.e 0) (by omega)).1 h
    simp only [window, above, Finset.mem_filter] at this
    exact hei this.1.1
  · intro h
    exact hPc0 ((hCH 0).1 ⟨by omega, h⟩)
  · intro x
    have hxlt : (x : ℕ) < D.a 1 := by have := x.2; omega
    constructor
    · intro h
      obtain ⟨hc', hm'⟩ := (hCH x).2 ((hmemC x hxlt).1 ⟨by have := x.2; omega, h⟩)
      exact hm'
    · intro h
      obtain ⟨hc', hm'⟩ := (hmemC x hxlt).2 ((hCH x).1 ⟨by have := x.2; omega, h⟩)
      exact hm'
  · intro x
    have hxlt : (x : ℕ) < D.a 1 := by have := x.2; omega
    constructor
    · intro h
      obtain ⟨hc', hm'⟩ := (hIH x).2 ((hmemR x hxlt).1 ⟨by have := x.2; omega, h⟩)
      exact hm'
    · intro h
      obtain ⟨hc', hm'⟩ := (hmemR x hxlt).2 ((hIH x).1 ⟨by have := x.2; omega, h⟩)
      exact hm'
  · intro hm
    rw [mem_map_rev, Fin.rev_zero] at hm
    exact hlY hm
  · intro x z hx hz
    rw [antiT_apply]
    have := x.2; have := z.2
    apply hcutZ
    · simp only [Fin.val_rev]; omega
    · simp only [Fin.val_rev]; omega
  · intro x
    have hx := x.2
    have h01 : D.a (0 + 1) = D.a 1 := rfl
    rw [mem_map_rev, mem_map_rev]
    have e1 : (Fin.castLE (by omega : s + 1 ≤ D.e 0 + 1) x).rev =
        (⟨D.e 0 - x, by omega⟩ : Fin (D.e 0 + 1)) := Fin.ext (by simp only [Fin.val_rev, Fin.val_castLE]; omega)
    have e2 : x.rev = (⟨s - x, by omega⟩ : Fin (s + 1)) := Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [e1, e2, hIZ (D.e 0 - x) (by omega), hChild.2.2 (s - x) (by omega)]
    have e3 : D.a 1 + (s - (x : ℕ)) = D.e 0 - x := by omega
    rw [e3]
    simp only [window, above, Finset.mem_filter]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, by omega⟩, h3⟩
  · intro x
    have hx := x.2
    have h01 : D.a (0 + 1) = D.a 1 := rfl
    rw [mem_map_rev, mem_map_rev]
    have e1 : (Fin.castLE (by omega : s + 1 ≤ D.e 0 + 1) x).rev =
        (⟨D.e 0 - x, by omega⟩ : Fin (D.e 0 + 1)) := Fin.ext (by simp only [Fin.val_rev, Fin.val_castLE]; omega)
    have e2 : x.rev = (⟨s - x, by omega⟩ : Fin (s + 1)) := Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [e1, e2, hCZ (D.e 0 - x) (by omega), hChild.2.1 (s - x) (by omega)]
    have e3 : D.a 1 + (s - (x : ℕ)) = D.e 0 - x := by omega
    rw [e3]
    simp only [window, above, Finset.mem_filter]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, by omega⟩, h3⟩

/-- **The first border of a profile as a `BorderHeads`**, with the mate board the proper padded
inverse of the profile. -/
theorem borderHeads_first_profile {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ}
    (O : ProfileOcc P f s) (hs : 0 < s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) :
    ∃ (B : BorderHeads jtSeries (O.mate.e 0) (Prof.span P + 1) (O.a 1 - 1) s)
      (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      B.L = Prof.properPaddedInverse P ∧
      (∀ x (hx : x < O.mate.e 0 + 1), (⟨x, hx⟩ : Fin (O.mate.e 0 + 1)) ∈ B.CZ ↔
        x ∈ window O.mate.Qc 0 (O.mate.e 0 + 1)) ∧
      (∀ x (hx : x < O.mate.e 0 + 1), (⟨x, hx⟩ : Fin (O.mate.e 0 + 1)) ∈ B.IZ ↔
        x ∈ window O.mate.Qr 0 (O.mate.e 0 + 1)) ∧
      IsChildBoard O.mate 0 LY CY IY ∧ B.Y = antiT LY := by
  have hr' : 1 ≤ O.r := O.r_pos
  have hr : 1 ≤ O.mate.r := hr'
  have hfl := O.flags
  have ha1 : ∀ j, j < O.r → O.a 1 ≤ O.a (j + 1) := fun j hj => hfl.a_le (by omega) (by omega)
  have hQr : ∀ ρ < O.mate.a 1, ρ ∈ O.mate.Qr ↔ ρ ∈ profRows P := by
    intro ρ hρ
    change ρ ∈ OccFlags.Qr (profRows P) O.r O.e ↔ _
    unfold OccFlags.Qr
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro ⟨j, hj, hjρ⟩
      have := O.e_eq j hj
      have := ha1 j hj
      change ρ < O.a 1 at hρ
      omega
  have hQc : ∀ c < O.mate.a 1, c ∈ O.mate.Qc ↔ c ∈ profCols P := by
    intro c hc
    change c ∈ OccFlags.Qc (profCols P) O.r O.a ↔ _
    unfold OccFlags.Qc
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro ⟨j, hj, hjc⟩
      have := ha1 j hj
      change c < O.a 1 at hc
      omega
  have hPc0 : 0 ∉ profCols P := fun h => by have := cols_pos P h; omega
  have hbal : Bal (profRows P) (profCols P) (O.mate.a 1) := by
    rw [bal_iff_hAt]
    exact hfl.hAt_a (by omega)
  have hP : bd toep (profRows P) (profCols P) ≠ 0 := by
    rw [bd_profile_proper]
    exact det_jtMatrix_ne_zero (P.xi_strictAnti.comp_strictMono (Fin.strictMono_succ))
      (P.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc)
      (fun i => P.zeta_le_xi_succ i)
  have hn : O.mate.a 1 ≤ Prof.span P + 1 := by
    have h2 := O.e_eq 0 (by omega)
    rw [zero_add] at h2
    have h3 := hfl.e_lt (i := 0) (j := O.r) (by omega) le_rfl
    have h4 := hfl.e_last
    change O.a 1 ≤ _
    omega
  exact borderHeads_first O.mate hs hr hfl.a_zero hd
    ⟨_, (O.mate_occ_eq (by have := O.r_pos; omega)).choose_spec⟩ hQr hQc hPc0 hfl.card hbal hP
    (Prof.isPaddedInverse_properPaddedInverse P) (mem_posSet_properCol P) (mem_posSet_properRow P) hn

end SkewRestorationClock.Cell
