/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.CutWindowBridge
import SkewExistenceAyb.Induction.EditedCoequal

/-!
# `app:edits`: `s_C = s_D` and `s_{C'} = s_{D'}`
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words MvPolynomial

/-- `D` carries the words of `G` from date `q`, of length `n`, with the bit `(l, x)` added. -/
def IsAddition (G D : Diagram) (l : Label) (x q n : ℕ) : Prop :=
  span D = n ∧ ∀ k ≤ n, wordX D k = addX (wordX G) l x q k ∧ wordY D k = addY (wordY G) l x q k

private theorem exists_removal {A : Diagram} (hA : IsConnectedSkew A) {l : Label} {i c : ℕ}
    (hi0 : 0 < i) (hic : i ≤ c) (hc : c < span A) (h1 : heightB A c = 1)
    (hbit : SkewRestorationClock.Words.support (wordX A) (wordY A) l i = 1)
    (hhigh : ∀ k, i ≤ k → k < c → 2 ≤ heightB A k) :
    ∃ C : Diagram, IsConnectedSkew C ∧ IsRemoval A C l i c := by
  obtain ⟨C, hC, hs, hw, -⟩ := exists_connectedSkew_of_closedWord
    (closedWord_remove (closedWord_wordX_wordY hA) hi0 hic hc hbit h1 hhigh)
  exact ⟨C, hC, hs, hw⟩

private theorem exists_first_cut {A : Diagram} (hA : IsConnectedSkew A) {i c : ℕ} (hic : i ≤ c)
    (hc : c < span A) (h1 : heightB A c = 1) :
    ∃ d, i ≤ d ∧ d ≤ c ∧ heightB A d = 1 ∧ ∀ k, i ≤ k → k < d → 2 ≤ heightB A k := by
  classical
  have hex : ∃ d, i ≤ d ∧ heightB A d = 1 := ⟨c, hic, h1⟩
  have hd := Nat.find_spec hex
  have hle : Nat.find hex ≤ c := Nat.find_min' hex ⟨hic, h1⟩
  refine ⟨Nat.find hex, hd.1, hle, hd.2, fun k hik hkd => ?_⟩
  have hne : heightB A k ≠ 1 := fun e => Nat.find_min hex hkd ⟨hik, e⟩
  have : 0 < heightB A k := (closedWord_wordX_wordY hA).height_pos k (by omega)
  omega

/-- Two removals from one word through the same cut, at different labeled sites, do not have the
same skew Schur function. -/
private theorem removal_cellSchur_ne {A C C' : Diagram} (hA : IsConnectedSkew A)
    (hC : IsConnectedSkew C) (hC' : IsConnectedSkew C') {x w : Label × ℕ} {c : ℕ}
    (h : IsRemoval A C w.1 w.2 c) (h' : IsRemoval A C' x.1 x.2 c) (hc : c < span A)
    (hxw : x ≠ w) (hw : w.2 ≤ c) (hx : x.2 ≤ c)
    (bw : SkewRestorationClock.Words.support (wordX A) (wordY A) w.1 w.2 = 1)
    (bx : SkewRestorationClock.Words.support (wordX A) (wordY A) x.1 x.2 = 1) :
    cellSchur C ≠ cellSchur C' := by
  intro e
  obtain ⟨-, hcard, -, hcY⟩ := coequal_invariants hC hC' e
  have area : ∀ (E : Diagram) (hE : IsConnectedSkew E) (v : Label × ℕ),
      IsRemoval A E v.1 v.2 c → v.2 ≤ c →
      SkewRestorationClock.Words.support (wordX A) (wordY A) v.1 v.2 = 1 →
      (E.card : ℤ) = (∑ k ∈ Finset.range c, heightB A k) - ((c : ℤ) - v.2) := by
    intro E hE v hr hv hbit
    rw [card_eq_sum_wordHeight hE, hr.1]
    have : ∀ k ∈ Finset.range c, wordHeight (wordX E) (wordY E) k
        = heightB A k - if v.2 ≤ k then 1 else 0 := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have e1 : wordHeight (wordX E) (wordY E) k = wordHeight (removeX (wordX A) v.1 v.2)
          (removeY (wordY A) v.1 v.2) k := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.mp hi
        rw [(hr.2 i (by omega)).1, (hr.2 i (by omega)).2]
      rw [e1, wordHeight_remove hbit]
      rfl
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_boole]
    have : (Finset.range c).filter (fun k => v.2 ≤ k) = Finset.Ico v.2 c := by
      ext k; simp [and_comm]
    rw [this, Nat.card_Ico, Nat.cast_sub hv]
  have h1 := area C hC w h hw bw
  have h2 := area C' hC' x h' hx bx
  have hpos : x.2 = w.2 := by
    have : (C.card : ℤ) = C'.card := by exact_mod_cast hcard
    omega
  have hl : x.1 ≠ w.1 := fun hl => hxw (Prod.ext hl hpos)
  rw [h.boundaryY hc, h'.boundaryY hc] at hcY
  set s := (boundaryY A).filter (· ≤ c) with hs
  have drop : ∀ (v : Label × ℕ), v.2 ≤ c →
      SkewRestorationClock.Words.support (wordX A) (wordY A) v.1 v.2 = 1 →
      (s.filter fun k => ¬ (k = v.2 ∧ v.1 = .Y)).card + (if v.1 = .Y then 1 else 0) = s.card := by
    intro v hv hbit
    obtain ⟨l, i⟩ := v
    cases l
    · simp
    · have hm : i ∈ s := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hbit⟩, hv⟩
        dsimp only at hv
        omega
      have : s.filter (fun k => ¬ (k = i ∧ Label.Y = Label.Y)) = s.erase i := by
        rw [← Finset.filter_ne']
        exact Finset.filter_congr fun k _ => by simp
      dsimp only
      rw [this, ite_eq_left rfl, Finset.card_erase_add_one hm]
  have d1 := drop w hw bw
  have d2 := drop x hx bx
  revert d1 d2 hl hcY
  cases x.1 <;> cases w.1 <;> simp <;> omega

private theorem prime_cellSchur {C : Diagram} (hC : IsConnectedSkew C) : Prime (cellSchur C) := by
  have : Irreducible (cellSchur C) := by
    rw [cellSchur_of_isConnectedSkew hC]
    exact barekatIrreducibility _ _
  exact this.prime

private theorem cellSchur_mem {C : Diagram} (hC : IsConnectedSkew C) {L : ℕ} (h : span C < L) :
    cellSchur C ∈ supported ℚ (lettersBelow L) := by
  obtain ⟨S⟩ := nonempty_seats hC
  refine mem_supported.mpr fun k hk => ?_
  exact lt_of_le_of_lt (S.vars_cellSchur_le hC hk) h

/-- **`s_C = s_D`** (`app:edits`, `subsec:terminal-products`): the removal of the last lost bit
from the prefix and the addition of the first to the suffix give coequal diagrams.  The height
hypotheses are those obtained from the cut at the lag. -/
theorem cellSchur_edits_eq {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (h : cellSchur F = cellSchur G) {q : ℕ} (hq0 : 0 < q) (hqN : q < span F)
    {x w : Label × ℕ} (hxw : x ≠ w) (hl : losses F G = {x, w}) (hqx : q ≤ x.2)
    (hxw2 : x.2 ≤ w.2) (hwL : w.2 ≤ span F - q) (cutF : heightB F (span F - q) = 1)
    (highF : ∀ k, w.2 ≤ k → k < span F - q → 2 ≤ heightB F k)
    (cutG : heightB G (q - 1) = 1) (highG : ∀ k, q ≤ k → k < x.2 → 2 ≤ heightB G k) :
    ∃ C D : Diagram, IsConnectedSkew C ∧ IsConnectedSkew D ∧
      IsRemoval F C w.1 w.2 (span F - q) ∧ IsAddition G D x.1 x.2 q (span F - q) ∧
      cellSchur C = cellSchur D := by
  obtain ⟨hs, -, -, -⟩ := coequal_invariants hF hG h
  set N := span F with hN
  set L := N - q with hL
  have hG' := isConnectedSkew_rotate hG
  have hsG' : span (rotate G) = N := by rw [span_rotate, hs]
  have mem : ∀ v ∈ ({x, w} : Finset (Label × ℕ)),
      SkewRestorationClock.Words.support (wordX F) (wordY F) v.1 v.2 = 1 ∧
        SkewRestorationClock.Words.support (wordX G) (wordY G) v.1 v.2 = 0 := by
    intro v hv
    rw [← hl] at hv
    exact (mem_losses.mp hv).2
  have mx := mem x (by simp)
  have mw := mem w (by simp)
  have turnbit : ∀ (l : Label) (i : ℕ), i ≤ N →
      SkewRestorationClock.Words.support (wordX G) (wordY G) l i = 0 →
      SkewRestorationClock.Words.support (wordX (rotate G)) (wordY (rotate G)) l.swap (N - i)
        = 1 := by
    intro l i hi h0
    have r := support_rotate hG (k := N - i) (by omega)
    have e : span G - (N - i) = i := by omega
    rw [e] at r
    cases l
    · have := r.1
      change SkewRestorationClock.Words.support _ _ .Y (N - i) = 1
      omega
    · have := r.2
      change SkewRestorationClock.Words.support _ _ .X (N - i) = 1
      omega
  have turnH : ∀ k < N, heightB (rotate G) k = heightB G (N - 1 - k) := by
    intro k hk
    rw [heightB_rotate hG (by omega), ← hs]
  have cutG' : heightB (rotate G) L = 1 := by
    rw [turnH L (by omega), show N - 1 - L = q - 1 by omega, cutG]
  -- the four cuts and the four edited diagrams
  obtain ⟨C, hC, rC⟩ := exists_removal hF (l := w.1) (i := w.2) (c := L) (by omega) hwL
    (by omega) cutF mw.1 highF
  obtain ⟨cx, hxc, hcL, cutx, highx⟩ := exists_first_cut hF (i := x.2) (c := L) (by omega)
    (by omega) cutF
  obtain ⟨Cx, hCx, rCx⟩ := exists_removal hF (l := x.1) (i := x.2) (c := cx) (by omega) hxc
    (by omega) cutx mx.1 highx
  have bx := turnbit x.1 x.2 (by omega) mx.2
  have bw := turnbit w.1 w.2 (by omega) mw.2
  obtain ⟨E, hE, rE⟩ := exists_removal hG' (l := x.1.swap) (i := N - x.2) (c := L) (by omega)
    (by omega) (by omega) cutG' bx (by
      intro k hk1 hk2
      rw [turnH k (by omega)]
      exact highG _ (by omega) (by omega))
  obtain ⟨dw, hwd, hdL, cutd, highd⟩ := exists_first_cut hG' (i := N - w.2) (c := L) (by omega)
    (by omega) cutG'
  obtain ⟨Ew, hEw, rEw⟩ := exists_removal hG' (l := w.1.swap) (i := N - w.2) (c := dw)
    (by omega) hwd (by omega) cutd bw highd
  -- the four entries
  obtain ⟨K1, e1, hK1, hK1m, he1, q1⟩ := signal_mul_eq hF hCx rCx (by omega) hxc (by omega)
    cutx mx.1
  obtain ⟨K2, e2, hK2, hK2m, he2, q2⟩ := signal_mul_eq hG' hE rE (by omega) (by omega)
    (by omega) cutG' bx
  obtain ⟨K3, e3, hK3, hK3m, he3, q3⟩ := signal_mul_eq hF hC rC (by omega) hwL (by omega)
    cutF mw.1
  obtain ⟨K4, e4, hK4, hK4m, he4, q4⟩ := signal_mul_eq hG' hEw rEw (by omega) hwd (by omega)
    cutd bw
  -- the terminal identity
  have term : ∀ v : Label × ℕ, ∃ σ : HField, (σ = 1 ∨ σ = -1) ∧
      (if v.1 = .Y then uA hF v.2 * vA hG' (N - v.2) else -(vA hF v.2 * uA hG' (N - v.2)))
        = σ * (signal hF v.1 v.2 * signal hG' v.1.swap (N - v.2)) := by
    rintro ⟨l, i⟩
    cases l
    · exact ⟨-1, Or.inr rfl, by
        change -(vA hF i * uA hG' (N - i)) = -1 * (vA hF i * uA hG' (N - i)); ring⟩
    · exact ⟨1, Or.inl rfl, by
        change uA hF i * vA hG' (N - i) = 1 * (uA hF i * vA hG' (N - i)); ring⟩
  have lp := loss_product hF hG h
  rw [hl, Finset.sum_pair hxw] at lp
  obtain ⟨sx, hsx, tx⟩ := term x
  obtain ⟨sw', hsw, tw⟩ := term w
  rw [← hN, tx, tw] at lp
  set φ := algebraMap Lambda HField with hφ
  have sq : ∀ a : HField, a = 1 ∨ a = -1 → a * a = 1 := by
    rintro a (rfl | rfl) <;> ring
  have key : φ (cellSchur Cx * cellSchur E * (K3 * K4))
      = (-(sw' * e3 * e4 * (sx * e1 * e2))) * φ (cellSchur C * cellSchur Ew * (K1 * K2)) := by
    have a1 : φ (cellSchur Cx) = e1 * (signal hF x.1 x.2 * φ K1) := by
      rw [q1, ← mul_assoc, sq e1 he1, one_mul]
    have a2 : φ (cellSchur E) = e2 * (signal hG' x.1.swap (N - x.2) * φ K2) := by
      rw [q2, ← mul_assoc, sq e2 he2, one_mul]
    have a3 : φ (cellSchur C) = e3 * (signal hF w.1 w.2 * φ K3) := by
      rw [q3, ← mul_assoc, sq e3 he3, one_mul]
    have a4 : φ (cellSchur Ew) = e4 * (signal hG' w.1.swap (N - w.2) * φ K4) := by
      rw [q4, ← mul_assoc, sq e4 he4, one_mul]
    simp only [map_mul, a1, a2, a3, a4]
    have s3 := sq e3 he3
    have s4 := sq e4 he4
    have s5 := sq sx hsx
    have s6 := sq sw' hsw
    set Fx := signal hF x.1 x.2
    set Gx := signal hG' x.1.swap (N - x.2)
    set Fw := signal hF w.1 w.2
    set Gw := signal hG' w.1.swap (N - w.2)
    have lp' : Fx * Gx = -(sx * sw' * (Fw * Gw)) := by
      linear_combination sx * lp - (Fx * Gx) * s5
    linear_combination (e1 * e2 * φ K1 * φ K2 * φ K3 * φ K4) * lp'
      + (sx * sw' * e1 * e2 * (Fw * Gw) * φ K1 * φ K2 * φ K3 * φ K4)
        * (e3 * e3 * s4 + s3)
  have dvd : cellSchur C ∣ cellSchur Cx * cellSchur E * (K3 * K4) := by
    have pm : ∀ a : HField, a = 1 ∨ a = -1 → ∀ b : HField, b = 1 ∨ b = -1 →
        a * b = 1 ∨ a * b = -1 := by
      rintro a (rfl | rfl) b (rfl | rfl) <;> simp
    have sign : (-(sw' * e3 * e4 * (sx * e1 * e2)) = 1)
        ∨ (-(sw' * e3 * e4 * (sx * e1 * e2)) = -1) := by
      rcases pm _ (pm _ (pm _ hsw _ he3) _ he4) _ (pm _ (pm _ hsx _ he1) _ he2) with p | p
      · exact Or.inr (by rw [p])
      · exact Or.inl (by rw [p, neg_neg])
    have inj := IsFractionRing.injective Lambda HField
    rcases sign with p | p <;> rw [p] at key
    · rw [one_mul] at key
      rw [inj key]
      exact Dvd.dvd.mul_right (dvd_mul_right _ _) _
    · rw [neg_one_mul, ← map_neg] at key
      rw [inj key, dvd_neg]
      exact Dvd.dvd.mul_right (dvd_mul_right _ _) _
  -- irreducibility
  have pc := prime_cellSchur hC
  have low : ∀ (K : Lambda) (d : ℕ), K ≠ 0 → d ≤ L → K ∈ supported ℚ (lettersBelow d) →
      ¬ cellSchur C ∣ K := by
    intro K d hK hd hm hdv
    refine hK (eq_zero_of_cellSchur_dvd hC rC.1 ?_ hdv)
    have mono : lettersBelow d ⊆ lettersBelow L := fun k (hk : (k : ℕ) < d) =>
      lt_of_lt_of_le hk hd
    exact supported_mono mono hm
  have hCE : cellSchur C ∣ cellSchur E := by
    rcases pc.dvd_or_dvd dvd with hab | hKK
    swap
    · rcases pc.dvd_or_dvd hKK with h3 | h4
      · exact absurd h3 (low K3 L hK3 le_rfl hK3m)
      · exact absurd h4 (low K4 dw hK4 hdL hK4m)
    rcases pc.dvd_or_dvd hab with ha | hb
    swap
    · exact hb
    exfalso
    rcases hcL.lt_or_eq with hlt | heq
    · have hm := cellSchur_mem hCx (L := L) (by rw [rCx.1]; exact hlt)
      exact Plan.cellSchur_ne_zero_of_connected hCx (eq_zero_of_cellSchur_dvd hC rC.1 hm ha)
    · rw [heq] at rCx
      exact removal_cellSchur_ne hF hC hCx rC rCx (by omega) hxw hwL (by omega) mw.1 mx.1
        (cellSchur_eq_of_dvd hC hCx ha)
  -- the suffix diagram is the turn of `E`
  have hD := isConnectedSkew_rotate hE
  refine ⟨C, rotate E, hC, hD, rC, ⟨by rw [span_rotate, rE.1], fun k hk => ?_⟩,
    (cellSchur_eq_of_dvd hC hE hCE).trans (cellSchur_rotate E).symm⟩
  have hkE : k ≤ span E := by rw [rE.1]; exact hk
  have eX := word_rotate hE .X hkE
  have eY := word_rotate hE .Y hkE
  change wordX (rotate E) k = wordY E (span E - k) at eX
  change wordY (rotate E) k = wordX E (span E - k) at eY
  rw [rE.1] at eX eY
  have hm : L - k ≤ N := by omega
  have gX := word_rotate hG .X (show L - k ≤ span G by omega)
  have gY := word_rotate hG .Y (show L - k ≤ span G by omega)
  change wordX (rotate G) (L - k) = wordY G (span G - (L - k)) at gX
  change wordY (rotate G) (L - k) = wordX G (span G - (L - k)) at gY
  have eq : span G - (L - k) = q + k := by omega
  rw [eq] at gX gY
  have site : L - k = N - x.2 ↔ q + k = x.2 := by omega
  have r := rE.2 (L - k) (by omega)
  rw [eX, eY, r.1, r.2]
  unfold removeX removeY addX addY
  rw [gX, gY]
  cases hx1 : x.1 <;> simp [Label.swap, site]

/-- **Both edited comparisons are coequal** (`s_C = s_D` and `s_{C'} = s_{D'}`), for a two-loss
pair with ordered sites. -/
theorem edited_comparisons {F G : Diagram} (hF : IsConnectedSkew F)
    (hG : IsConnectedSkew G) (h : cellSchur F = cellSchur G) {q : ℕ} (hq : IsLag hF hG q)
    {x w y z : Label × ℕ} (hxw : x ≠ w) (hyz : y ≠ z) (h1 : losses F G = {x, w})
    (h2 : losses G F = {y, z}) (hxy : x.2 ≤ y.2) (hyz' : y.2 ≤ z.2) (hzw : z.2 ≤ w.2) :
    (∃ C D : Diagram, IsConnectedSkew C ∧ IsConnectedSkew D ∧
      IsRemoval F C w.1 w.2 (span F - q) ∧ IsAddition G D x.1 x.2 q (span F - q) ∧
      cellSchur C = cellSchur D) ∧
    ∃ C' D' : Diagram, IsConnectedSkew C' ∧ IsConnectedSkew D' ∧
      IsRemoval G C' z.1 z.2 (span F - q) ∧ IsAddition F D' y.1 y.2 q (span F - q) ∧
      cellSchur C' = cellSchur D' := by
  obtain ⟨hq0, hqN, qx, wL, cut1, cut1G, cut0, cut0G, lowG, high, highF, highG⟩ :=
    edit_heights cutAtLag hF hG h hq hxw hyz h1 h2 hxy hyz' hzw
  have hs : span F = span G := (coequal_invariants hF hG h).1
  refine ⟨cellSchur_edits_eq hF hG h hq0 hqN hxw h1 qx (by omega) wL cut1 high cut0G lowG, ?_⟩
  have := cellSchur_edits_eq hG hF h.symm hq0 (by omega) hyz h2 (by omega) hyz' (by omega)
    (by rw [← hs]; exact cut1G) (by rw [← hs]; exact highG) cut0 highF
  rwa [← hs] at this

end SkewExistenceAyb.Induction
