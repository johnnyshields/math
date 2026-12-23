/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleSlotValues
import SkewRestorationBash.Exit.MultipleWindowOfCuts
import SkewRestorationBash.GeneralMarkSolution

/-!
# The reference agreement and the slot values for the two caps

`link_gap_reference_words` and `link_slot_values` use the link only through two facts: the rows and
columns of the numerator at a position are the mate's at the shifted position (up to the deleted
flags).  Here those two facts are abstracted (`GapFlagLink`), the agreement and the slot values
are proved once from them, and the top cap and the bottom cap supply them from `cap_row/col_mem_iff`
and `bot_row/col_mem_iff`.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewAreaInduction

section Generic

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} {c : SelectedCoordinate X hX}
  {n1 nx d : ℕ} {J J' : Type*} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
  {r s : J ↪ Fin (d + 1)} {r' s' : J' ↪ Fin (d + 1)}

/-- **The gap reference agreement for any numerator.**  If the numerator's retained rows and
columns at the window positions are the mate's at the window grid, and the actual and reference
windows have equal label sets, the mate's rows and columns at `j p + r₀` are the reference
diagram's word bits at `k p + r₀`. -/
theorem gap_reference_words {m : ℕ} (P : SkewGluing.Profile m) (Qc : CornerGluing.Profile n1)
    (Paux : CornerGluing.Profile nx)
    (W : ResidueChildWindow c ((Qc.topVar : ℕ) + 1) (d + 1) (Fin n1) J r s)
    (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J' r' s')
    (hWr : W.rows = (Fin.succEmb n1).trans (residueProbeRows Qc))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols Qc))
    (hUr : U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux))
    (hUc : U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux))
    (hflags : Set.range r = Set.range r' ∧ Set.range s = Set.range s')
    {j k p w : ℕ} (hdp : w + 1 + (d + 1) = p) (hUs : U.start = k * p + (w + 1))
    (hZR : ∀ i : Fin (d + 1), (((W.start + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin n1 => Qc.xi x.succ) ↔
      ((j * p + (w + 1) + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin m => P.xi x.succ)))
    (hZC : ∀ i : Fin (d + 1), (((W.start + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin n1 => Qc.zeta x.castSucc) ↔
      ((j * p + (w + 1) + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin m => P.zeta x.castSucc)))
    (hpU : ∀ i : Fin (d + 1), 0 < U.start + i.val ∧ U.start + i.val < span Paux.cells) :
    ∀ r₀ : ℕ, w < r₀ → r₀ < p →
      ((((j * p + r₀ : ℕ) : ℤ) ∈ Set.range (fun x : Fin m => P.xi x.succ)) ↔
          Xw Paux.cells ((k * p + r₀ : ℕ) : ℤ) = 1) ∧
        ((((j * p + r₀ : ℕ) : ℤ) ∈ Set.range (fun x : Fin m => P.zeta x.castSucc)) ↔
          Yw Paux.cells ((k * p + r₀ : ℕ) : ℤ) = 1) := by
  intro r₀ hr0 hr1
  let i : Fin (d + 1) := ⟨r₀ - (w + 1), by omega⟩
  have hi : w + 1 + i.val = r₀ := by change w + 1 + (r₀ - (w + 1)) = r₀; omega
  have e2 : k * p + r₀ = U.start + i.val := by rw [hUs]; omega
  have e3 : j * p + (w + 1) + i.val = j * p + r₀ := by omega
  constructor
  · have a1 := window_row_positions Qc W hWr i
    have a2 := window_row_positions Paux U hUr i
    have a3 := hZR i
    rw [e3] at a3
    have a4 := (original_profile_proper_flag_words Paux (k := ((U.start + i.val : ℕ) : ℤ))
      (by exact_mod_cast (hpU i).1) (by exact_mod_cast (hpU i).2)).1
    rw [e2, ← a4, ← a2, ← hflags.1, a1]
    exact a3.symm
  · have a1 := window_col_positions Qc W hWc i
    have a2 := window_col_positions Paux U hUc i
    have a3 := hZC i
    rw [e3] at a3
    have a4 := (original_profile_proper_flag_words Paux (k := ((U.start + i.val : ℕ) : ℤ))
      (by exact_mod_cast (hpU i).1) (by exact_mod_cast (hpU i).2)).2
    rw [e2, ← a4, ← a2, ← hflags.2, a1]
    exact a3.symm

/-- The top cap's window flags are the mate's, shifted by `ζ_l`. -/
theorem cap_gap_flags {m : ℕ} (P : SkewGluing.Profile m) {f l : ℕ} (h : CapHyps P f l)
    (Q : SkewGluing.Profile l) (hQx : Q.xi = (capBoard P h).row) (hQz : Q.zeta = (capBoard P h).col)
    {W₀ j p w d : ℕ}
    (hWs : (W₀ : ℤ) + P.zeta ⟨l, by have := h.hl; omega⟩ = ((j * p + (w + 1) : ℕ) : ℤ))
    (hpos : 0 < W₀)
    (hLcut : ∀ hlt : l + 2 ≤ m, P.xi ⟨l + 2, by omega⟩ < P.zeta ⟨l, by have := h.hl; omega⟩)
    (hdelR : ∀ i : Fin (d + 1), ((j * p + (w + 1) + i.val : ℕ) : ℤ) ≠ P.xi ⟨f + 1, by
      have := h.hl; have := h.hfl; omega⟩) (i : Fin (d + 1)) :
    ((((W₀ + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin l => Q.xi x.succ)) ↔
      ((j * p + (w + 1) + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin m => P.xi x.succ)) ∧
    ((((W₀ + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin l => Q.zeta x.castSucc)) ↔
      ((j * p + (w + 1) + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin m => P.zeta x.castSucc)) := by
  have e : ((j * p + (w + 1) + i.val : ℕ) : ℤ) = ((W₀ + i.val : ℕ) : ℤ) +
      P.zeta ⟨l, by have := h.hl; omega⟩ := by
    have := hWs; push_cast at this ⊢; linarith
  have hx0 : (0 : ℤ) < ((W₀ + i.val : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < W₀ + i.val)
  constructor
  · have := cap_row_mem_iff P h Q hQx hx0 hLcut
    rw [← e] at this
    rw [this]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', hdelR i⟩⟩
  · have := cap_col_mem_iff P h Q hQz hx0
    rw [← e] at this
    exact this

/-- The bottom cap's window flags are the mate's (shift `ζ_m = 0`), without the deleted column. -/
theorem bot_gap_flags {m : ℕ} (P : SkewGluing.Profile m) {f l n' : ℕ} (h : BotCapHyps P f l n')
    (Q : SkewGluing.Profile n') (hQx : Q.xi = (botBoard P h).row)
    (hQz : Q.zeta = (botBoard P h).col) {W₀ j p w d : ℕ} (hWs : W₀ = j * p + (w + 1))
    (htop : ∀ i : Fin (d + 1), ((W₀ + i.val : ℕ) : ℤ) < Q.xi 0)
    (hFcut : ∀ hF : 0 < f, P.xi ⟨f + 1, by have := h.hm; omega⟩ <
      P.zeta ⟨f - 1, by have := h.hm; omega⟩)
    (hdelC : ∀ i : Fin (d + 1), ((j * p + (w + 1) + i.val : ℕ) : ℤ) ≠ P.zeta ⟨l, by
      have := h.hl; omega⟩) (i : Fin (d + 1)) :
    ((((W₀ + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin n' => Q.xi x.succ)) ↔
      ((j * p + (w + 1) + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin m => P.xi x.succ)) ∧
    ((((W₀ + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin n' => Q.zeta x.castSucc)) ↔
      ((j * p + (w + 1) + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin m => P.zeta x.castSucc)) := by
  have e : ((W₀ + i.val : ℕ) : ℤ) = ((j * p + (w + 1) + i.val : ℕ) : ℤ) := by
    rw [hWs]
  constructor
  · exact (bot_row_mem_iff P h Q hQx (htop i)).trans (by rw [e])
  · have := bot_col_mem_iff P h Q hQx hQz (htop i) hFcut
    rw [this, e]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', hdelC i⟩⟩

/-- **Slot values of any numerator at its initial period.**  `hrowZ`/`hcolZ` are the two facts of the
flag lemmas at the slot residues: a retained row of the numerator is the mate's at the child's
start, and a mate column there is a column of the numerator. -/
theorem slot_values_generic {H : Diagram} (hH : IsConnectedSkew H) {n1 : ℕ}
    (Q : SkewGluing.Profile n1) {ω : MarkedInner} {s t : ℤ} (hω : ω.IsLegal)
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {A : Diagram} (hA : IsConnectedSkew A) {a : ℕ}
    (hhead : ∀ x : ℤ, 0 ≤ x → x ≤ ω.widthZ →
      Xw H (((a * ω.period.toNat : ℕ) : ℤ) + x) = Xw (ω.compose A) x ∧
        Yw H (((a * ω.period.toNat : ℕ) : ℤ) + x) = Yw (ω.compose A) x)
    (htop : (ω.widthZ : ℤ) < Q.xi 0)
    (hin : a * ω.period.toNat + ω.width < span H)
    (hrowZ : ∀ r : ℕ, 0 < r → (r : ℤ) ≤ ω.widthZ → (r : ℤ) ∈ Set.range (fun x : Fin n1 => Q.xi x.succ) →
      ((a * ω.period.toNat + r : ℕ) : ℤ) ∈
        Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.xi x.succ))
    (hcolZ : ∀ r : ℕ, 0 < r → (r : ℤ) ≤ ω.widthZ →
      ((a * ω.period.toNat + r : ℕ) : ℤ) ∈
        Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.zeta x.castSucc) →
      (r : ℤ) ∈ Set.range (fun x : Fin n1 => Q.zeta x.castSucc)) :
    (∀ r : ℕ, (r : ℤ) ∈ holesB ω.case s t → Xw Q.cells (r : ℤ) = 0) ∧
      (∀ r : ℕ, (r : ℤ) ∈ holesA ω.case s t → Yw Q.cells (r : ℤ) = 1) := by
  obtain ⟨hX0, hY0⟩ := slot_values_initial hω hph hp hA
  let Qc := SkewRibbonPeriod.toCornerProfile Q
  have hspanQ : (span Q.cells : ℤ) = Q.xi 0 := by
    change (CornerGluing.span Qc.cells : ℤ) = _
    rw [Qc.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
    rfl
  have hconn : IsConnectedSkew Q.cells := Q.isConnectedSkew_cells
  constructor
  · intro r hr
    have hrb := (SkewRibbonPeriod.holesB_bounds hph hr)
    by_cases h0 : r = 0
    · subst h0; simp [Xw_zero]
    have hrpos : 0 < r := Nat.pos_of_ne_zero h0
    have hbit := Xw_bit hconn (k := (r : ℤ)) (by positivity) (by rw [hspanQ]; omega)
    rcases hbit with hb | hb
    · exact hb
    · exfalso
      have h1 := (original_profile_proper_flag_words Qc (k := (r : ℤ)) (by exact_mod_cast hrpos)
        (by change (r : ℤ) < (span Q.cells : ℤ); rw [hspanQ]; omega)).1.mpr hb
      have h2 := hrowZ r hrpos hrb.2 h1
      have hyH := (rows_mem_iff_word hH (x := a * ω.period.toNat + r) (by omega)
        (by have : (r : ℤ) ≤ ω.width := hrb.2; omega)).mp h2
      have hh := (hhead (r : ℤ) (by positivity) hrb.2).1
      have e : ((a * ω.period.toNat + r : ℕ) : ℤ) = ((a * ω.period.toNat : ℕ) : ℤ) + (r : ℤ) := by
        push_cast; ring
      rw [e] at hyH
      rw [hyH, hX0 r hr] at hh
      omega
  · intro r hr
    have hrb := (SkewRibbonPeriod.holesA_bounds hph hr)
    by_cases h0 : r = 0
    · subst h0; simp [Yw_zero]
    have hrpos : 0 < r := Nat.pos_of_ne_zero h0
    have hh := (hhead (r : ℤ) (by positivity) hrb.2).2
    rw [hY0 r hr] at hh
    have e : ((a * ω.period.toNat + r : ℕ) : ℤ) = ((a * ω.period.toNat : ℕ) : ℤ) + (r : ℤ) := by
      push_cast; ring
    have hyH : ((a * ω.period.toNat + r : ℕ) : ℤ) ∈
        Set.range (fun k : Fin (cellProfile H).1 => (cellProfile H).2.zeta k.castSucc) :=
      (cols_mem_iff_word hH (x := a * ω.period.toNat + r) (by omega)
        (by have : (r : ℤ) ≤ ω.width := hrb.2; omega)).mpr (by rw [e]; exact hh)
    exact (original_profile_proper_flag_words Qc (k := (r : ℤ)) (by exact_mod_cast hrpos)
      (by change (r : ℤ) < (span Q.cells : ℤ); rw [hspanQ]; omega)).2.mp
      (hcolZ r hrpos hrb.2 hyH)

end Generic

section CapSlots

/-- **Slot values of the top cap at its initial period.** -/
theorem cap_slot_values {H : Diagram} (hH : IsConnectedSkew H) {f l : ℕ}
    (h : CapHyps (cellProfile H).2 f l) (Q : SkewGluing.Profile l)
    (hQx : Q.xi = (capBoard (cellProfile H).2 h).row)
    (hQz : Q.zeta = (capBoard (cellProfile H).2 h).col)
    {ω : MarkedInner} {s t : ℤ} (hω : ω.IsLegal) (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period)
    {A : Diagram} (hA : IsConnectedSkew A) {a : ℕ}
    (hζ : (cellProfile H).2.zeta ⟨l, by have := h.hl; omega⟩ = ((a * ω.period.toNat : ℕ) : ℤ))
    (hhead : ∀ x : ℤ, 0 ≤ x → x ≤ ω.widthZ →
      Xw H (((a * ω.period.toNat : ℕ) : ℤ) + x) = Xw (ω.compose A) x ∧
        Yw H (((a * ω.period.toNat : ℕ) : ℤ) + x) = Yw (ω.compose A) x)
    (htop : (ω.widthZ : ℤ) < Q.xi 0) (hin : a * ω.period.toNat + ω.width < span H)
    (hLcut : ∀ hlt : l + 2 ≤ (cellProfile H).1, (cellProfile H).2.xi ⟨l + 2, by omega⟩ <
      (cellProfile H).2.zeta ⟨l, by have := h.hl; omega⟩) :
    (∀ r : ℕ, (r : ℤ) ∈ holesB ω.case s t → Xw Q.cells (r : ℤ) = 0) ∧
      (∀ r : ℕ, (r : ℤ) ∈ holesA ω.case s t → Yw Q.cells (r : ℤ) = 1) := by
  have hpos (r : ℕ) : ((a * ω.period.toNat + r : ℕ) : ℤ) = (r : ℤ) + (cellProfile H).2.zeta
      ⟨l, by have := h.hl; omega⟩ := by rw [hζ]; push_cast; ring
  refine slot_values_generic hH Q hω hph hp hA hhead htop hin ?_ ?_
  · intro r hr hrw h1
    have := (cap_row_mem_iff (cellProfile H).2 h Q hQx (x := (r : ℤ)) (by exact_mod_cast hr)
      hLcut).mp h1
    rw [hpos r]; exact this.1
  · intro r hr hrw h1
    rw [hpos r] at h1
    exact (cap_col_mem_iff (cellProfile H).2 h Q hQz (x := (r : ℤ)) (by exact_mod_cast hr)).mpr h1

/-- **Slot values of the bottom cap at its initial period**, which is the first period of the mate
(`a = 0`). -/
theorem bot_slot_values {H : Diagram} (hH : IsConnectedSkew H) {f l n' : ℕ}
    (h : BotCapHyps (cellProfile H).2 f l n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (botBoard (cellProfile H).2 h).row)
    (hQz : Q.zeta = (botBoard (cellProfile H).2 h).col)
    {ω : MarkedInner} {s t : ℤ} (hω : ω.IsLegal) (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period)
    {A : Diagram} (hA : IsConnectedSkew A)
    (hhead : ∀ x : ℤ, 0 ≤ x → x ≤ ω.widthZ →
      Xw H (((0 * ω.period.toNat : ℕ) : ℤ) + x) = Xw (ω.compose A) x ∧
        Yw H (((0 * ω.period.toNat : ℕ) : ℤ) + x) = Yw (ω.compose A) x)
    (htop : (ω.widthZ : ℤ) < Q.xi 0) (hin : 0 * ω.period.toNat + ω.width < span H)
    (hFcut : ∀ hF : 0 < f, (cellProfile H).2.xi ⟨f + 1, by have := h.hm; omega⟩ <
      (cellProfile H).2.zeta ⟨f - 1, by have := h.hm; omega⟩)
    (hdelC : ∀ x : ℤ, 0 < x → x ≤ ω.widthZ → x ≠ (cellProfile H).2.zeta ⟨l, by
      have := h.hl; omega⟩) :
    (∀ r : ℕ, (r : ℤ) ∈ holesB ω.case s t → Xw Q.cells (r : ℤ) = 0) ∧
      (∀ r : ℕ, (r : ℤ) ∈ holesA ω.case s t → Yw Q.cells (r : ℤ) = 1) := by
  have hpos (r : ℕ) : ((0 * ω.period.toNat + r : ℕ) : ℤ) = (r : ℤ) := by push_cast; ring
  refine slot_values_generic hH Q hω hph hp hA hhead htop hin ?_ ?_
  · intro r hr hrw h1
    rw [hpos r]
    exact (bot_row_mem_iff (cellProfile H).2 h Q hQx (x := (r : ℤ)) (by omega)).mp h1
  · intro r hr hrw h1
    rw [hpos r] at h1
    exact (bot_col_mem_iff (cellProfile H).2 h Q hQx hQz (x := (r : ℤ)) (by omega) hFcut).mpr
      ⟨h1, hdelC (r : ℤ) (by exact_mod_cast hr) hrw⟩

end CapSlots


end SkewRestorationBash
