/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.FourWords
import SkewExistenceAyb.Coefficient.Opening
import SkewExistenceAyb.Boundary.Width
import SkewExistenceAyb.Prefix.Principal

/-!
# Clauses completing earlier statements

Clauses of `shields-2026-skew-existence-ayb.tex` which follow from the proved statements.

* `Coequal.width_dvd`: `lem:width` with the divisibility `p ∣ K`.
* `paired_second`: the second signals in `lem:paired-input`, `V_B = R V_A` and
  `V_{A*} = R V_{B*}`.
* `PrincipalSquare.principal_prefix_losses`: `lem:principal-prefix` with its first alternative
  stated as at most two losses.
* `Induction.cutAtLag` and `Induction.closedWord_four_edits'`: the cut at the lag, and the four
  edited words without it as a hypothesis.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff X)

variable {N m H p : ℕ} {F G A B : Diagram}

/-- **`lem:width`, with `p ∣ K`**: the covering item has width `l = H + K`, `0 ≤ K ≤ u`, and every
common divisor `p` of the support of the first diagonal divides `K`. -/
theorem Coequal.width_dvd (h : Coequal F G N) (hN : N = m + H) (hH : 0 < H)
    (vX : VanishesBelow (ent h.xM) N m) {u : ℕ} (hu : 1 ≤ u) (hum : u < m)
    (ne : diagList (ent h.xM) m u ≠ 0) (least : ∀ i < u, diagList (ent h.xM) m i = 0)
    (grid : ∀ i, diagList (ent h.xM) m i ≠ 0 → p ∣ i) :
    ∃ l, H ≤ l ∧ l - H ≤ u ∧ p ∣ l - H ∧ h.Covers u H u (u + l) ∧
      (∀ b e, h.Covers u H b e → b = u ∧ e = u + l) ∧
      (H < l → ∃ (D D' : Diagram) (M : Matched (D := D) (D' := D') h u l),
        h.UpperEnds m u l (l - H) (chi M.left.connected)) := by
  obtain ⟨l, hl, hK, cov, uniq, ends⟩ := h.width hN hH vX hu hum ne least
  refine ⟨l, hl, hK, ?_, cov, uniq, ends⟩
  rcases hl.eq_or_lt with e | e
  · rw [← e, Nat.sub_self]; exact dvd_zero p
  obtain ⟨D, D', M, U⟩ := ends e
  have h2 := grid (u + (l - H)) (by rw [U.end_eq]; exact neg_ne_zero.mpr ne)
  exact (Nat.dvd_add_right (grid u ne)).mp h2

/-- **`lem:paired-input`, the second signals**: with `R = U_B / U_A`, `V_B = R V_A`, and
`V_{A*} = R V_{B*}` through order `N`. -/
theorem paired_second (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hs : cellSchur A = cellSchur B) :
    hS * uS hB = uS hB * (uS hA)⁻¹ * (hS * uS hA) ∧
      ∀ n ≤ span A, coeff n (hS * uS (isConnectedSkew_rotate hA))
        = coeff n (uS hB * (uS hA)⁻¹ * (hS * uS (isConnectedSkew_rotate hB))) := by
  have inv : (uS hA)⁻¹ * uS hA = 1 := by rw [mul_comm]; exact uS_mul_inv hA
  refine ⟨?_, fun n hn => ?_⟩
  · rw [show uS hB * (uS hA)⁻¹ * (hS * uS hA) = hS * uS hB * ((uS hA)⁻¹ * uS hA) by ring, inv,
      mul_one]
  have W : Agree (span A) (wS hA) (wS hB) := fun k hk => by
    have e := congrFun (congrFun (toep_wS_eq hA hB hs rfl) ⟨k, by omega⟩) 0
    simpa [toep] using e
  have e1 : hS * uS (isConnectedSkew_rotate hA)
      = (uS hA)⁻¹ * hS * wS hA := by
    rw [wS, show (uS hA)⁻¹ * hS * (uS hA * uS (isConnectedSkew_rotate hA))
      = hS * uS (isConnectedSkew_rotate hA) * ((uS hA)⁻¹ * uS hA) by ring, inv, mul_one]
  have e2 : uS hB * (uS hA)⁻¹ * (hS * uS (isConnectedSkew_rotate hB))
      = (uS hA)⁻¹ * hS * wS hB := by
    rw [wS]; ring
  rw [e1, e2]
  exact (Agree.mul (n := span A) (f := (uS hA)⁻¹ * hS) (f' := (uS hA)⁻¹ * hS) (fun _ _ => rfl)
    W) n hn

/-- A loss of a lower triangular pair is a diagonal entry: `1` at a lost input and `-1` at a lost
output. -/
theorem Coequal.diagK_of_mem_losses (h : Coequal F G N) (hl : h.Lower) {v : Label × ℕ}
    (hv : v ∈ Induction.losses F G) :
    v.2 ≤ N ∧ h.diagK v.2 = if v.1 = Label.Y then 1 else -1 := by
  obtain ⟨l, i⟩ := v
  rw [Induction.mem_losses, h.span_left] at hv
  obtain ⟨hi, s1, s0⟩ := hv
  dsimp only
  have i0 : i ≠ 0 := by
    rintro rfl
    cases l <;> simp [support, wordX_zero, wordY_zero] at s1 s0
  have iN : i ≠ N := by
    intro e
    have a1 := wordX_span h.left
    have a2 := wordX_span h.right
    have b1 := wordY_span h.left
    have b2 := wordY_span h.right
    rw [h.span_left, ← e] at a1 b1
    rw [h.span_right, ← e] at a2 b2
    cases l
    · simp [support, a1] at s1 s0
    · simp [support, b1] at s1
  have memY : ∀ E : Diagram, span E = N → (i ∈ boundaryY E ↔ wordY E i = 1) := by
    intro E hE
    simp only [boundaryY, Finset.mem_filter, Finset.mem_range, hE]
    exact ⟨fun c => c.2, fun c => ⟨hi, c⟩⟩
  have memX : ∀ E : Diagram, span E = N → (i ∈ boundaryX E ↔ wordX E i = 1) := by
    intro E hE
    simp only [boundaryX, Finset.mem_filter, Finset.mem_range, hE]
    exact ⟨fun c => c.2, fun c => ⟨hi, c⟩⟩
  have bG := (closedWord_wordX_wordY h.right).binary i (by omega) (by rw [h.span_right]; omega)
  refine ⟨by omega, ?_⟩
  cases l
  · rw [ite_eq_right (by decide)]
    refine h.diagK_of_loss_output hl (by omega) (by omega) (fun c => ?_)
      ((memX G h.span_right).mpr ?_)
    · rw [memX F h.span_left] at c
      simp [support, c] at s1
    · rcases bG.1 with x | x
      · simp [support, x] at s0
      · exact x
  · rw [ite_eq_left rfl]
    refine h.diagK_of_loss_input hl (by omega) (by omega)
      ((memY F h.span_left).mpr (by simpa [support] using s1)) (fun c => ?_)
    rw [memY G h.span_right] at c
    simp [support, c] at s0

/-- If the diagonal of a lower triangular pair is supported on two positions, there are at most
two losses. -/
theorem Coequal.card_losses_le_two (h : Coequal F G N) (hl : h.Lower) {a b : ℕ}
    (two : ∀ i ≤ N, h.diagK i ≠ 0 → i = a ∨ i = b) : (Induction.losses F G).card ≤ 2 := by
  have key : ∀ v ∈ Induction.losses F G, v.2 = a ∨ v.2 = b := fun v hv => by
    obtain ⟨hN, k⟩ := h.diagK_of_mem_losses hl hv
    exact two _ hN (by rw [k]; split_ifs <;> simp)
  have inj : Set.InjOn Prod.snd (Induction.losses F G : Set (Label × ℕ)) := by
    rintro ⟨l, i⟩ hv ⟨l', j⟩ hw (e : i = j)
    subst e
    have k1 := (h.diagK_of_mem_losses hl hv).2
    have k2 := (h.diagK_of_mem_losses hl hw).2
    rw [k1] at k2
    dsimp only at k2
    have ne : (1 : HField) ≠ -1 := fun c => by
      have : (2 : HField) = 0 := by linear_combination c
      exact two_ne_zero this
    have : l = l' := by
      cases l <;> cases l' <;> first
        | rfl
        | exact absurd k2 ne.symm
        | exact absurd k2 ne
    rw [this]
  rw [← Finset.card_image_of_injOn inj]
  refine (Finset.card_le_card (t := {a, b}) fun x hx => ?_).trans Finset.card_le_two
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  simpa using key v hv

/-- **`lem:principal-prefix`, with the alternative of `lem:losses`**: either there are at most two
losses, or `φ = z + O(z^{c+2})`, `R[p+s] = 0` and the rows `p + s` of `X` and `X'` vanish. -/
theorem PrincipalSquare.principal_prefix_losses {p M c : ℕ} {h : Coequal F G N}
    {φ V : PowerSeries HField} (Q : PrincipalSquare h p M c φ V) :
    (Induction.losses F G).card ≤ 2 ∨
      (∀ k ≤ c + 1, coeff k φ = coeff k X) ∧
        (∀ s, 0 < s → s ≤ c → coeff (p + s) h.ratio = 0) ∧
          ∀ r, 0 < r → r ≤ c → ∀ j ≤ N,
            ent h.xM (p + r) j = 0 ∧
              substXY φ (fun a b => ent h.xM a b) (p + r) j = 0 :=
  Q.principal_prefix.imp_left fun two => h.card_losses_le_two Q.lower two

namespace Induction

/-- **The cut at the lag** (`CutAtLagStatement`), from `lem:first-coefficient`. -/
theorem cutAtLag : CutAtLagStatement := by
  intro A B hA hB hs q hq
  have hN : span B = span A := Coequal.span_right ⟨hA, hB, hs, rfl⟩
  have nt : ¬ IsTranslate A B := fun t => hq.differ (by
    have : uA hA = uA hB := SkewExistenceAyb.uA_congr hA hB hN.symm fun k hk =>
      words_of_isTranslate hA t hk
    rw [this])
  obtain ⟨l, -, -, hcut, -, hu, -, hg⟩ := Coefficient.first_coefficient hA hB rfl hN nt
  have lq : l = q := by
    rcases lt_trichotomy l q with c | c | c
    · exact absurd (by rw [hq.agree l c, sub_self]) hg.ne_zero
    · exact c
    · exact absurd (hu q c).symm hq.differ
  subst lq
  exact hcut.2

/-- **`eq:four-edits`**: the four edited words are closed words of span `N - q`. -/
theorem closedWord_four_edits' (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (hs : cellSchur F = cellSchur G) {q : ℕ} (hq : IsLag hF hG q) {x w y z : Label × ℕ}
    (hxw : x ≠ w) (hyz : y ≠ z) (h1 : losses F G = {x, w}) (h2 : losses G F = {y, z})
    (xy : x.2 ≤ y.2) (yz : y.2 ≤ z.2) (zw : z.2 ≤ w.2) :
    q ≤ x.2 ∧ w.2 ≤ span F - q ∧
      ClosedWord (span F - q) (removeX (wordX F) w.1 w.2) (removeY (wordY F) w.1 w.2) ∧
      ClosedWord (span F - q) (addX (wordX G) x.1 x.2 q) (addY (wordY G) x.1 x.2 q) ∧
      ClosedWord (span F - q) (removeX (wordX G) z.1 z.2) (removeY (wordY G) z.1 z.2) ∧
      ClosedWord (span F - q) (addX (wordX F) y.1 y.2 q) (addY (wordY F) y.1 y.2 q) :=
  closedWord_four_edits cutAtLag hF hG hs hq hxw hyz h1 h2 xy yz zw

end Induction

end SkewExistenceAyb
