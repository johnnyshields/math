/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedInduction.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Proper.RedGridded2
import SkewRestorationClock.Proper.RedMean
import SkewRestorationClock.Proper.RedMeanLists
import SkewRestorationClock.Proper.RedMean2
import SkewRestorationClock.Proper.RedBlueFiber

/-!
# `lem:red-supply`: the abstract induction on the cost

Formalizes `shields-2026-skew-restoration-clock.tex`, «Active shifts in a proper subgroup»
(`lem:red-supply`, proof): "Induct on `A`, keeping also the full identity (`eq:red-law`) for the
residue means on the `q`-cycle and disjointness of the frequencies of `F̄_A` from those of `β`."

`RedAbs` collects the data of the induction as lists on `ℤ`: the red levels `F a = Z_{a-h}` and the
blue levels `G c = (B₀)_{c-b}` (`p`-periodic, skew), the leading data (`β = G 0` `q`-periodic of
least period `q`, `F 0` `q`-periodic off the class `w`, `F̄_0 ⋆ β = 0`), the three-combination
identity at the low triples (`hact`), the least active shift `x` (`hθx`, with the low-range facts
`hxlow`, `hxΛ`), and the generation of `d_*` by the active shifts (`hgen`).  The vanishing blue
increment is derived (`blueIncrement_all`).
`red_induction`: for every `A ≤ Lmax`, `F_A` is regular at `q` (off the simultaneous class), `G_A`
has period `d` at private ends, and `F̄_A ⋆ β = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open SkewRestorationClock.Domino

variable {K : Type*} [Field K]

/-- The simultaneous class of the red level of signed degree `v`: input `≡ w`, output `≡ 0`. -/
def SimultL (q : ℕ) (w v i : ℤ) : Prop := i ≡ w [ZMOD q] ∧ i + v ≡ 0 [ZMOD q]

/-- **The data of the induction of `lem:red-supply`.** -/
structure RedAbs (K : Type*) [Field K] (p q d : ℕ) [NeZero q] (w h b : ℤ) (Lmax : ℕ) where
  F : ℕ → ℤ → K
  G : ℕ → ℤ → K
  hp0 : 0 < p
  hqp : q ∣ p
  hqd : q ∣ d
  hhw : h ≡ w [ZMOD q]
  hFp : ∀ a x, F a (x + p) = F a x
  hGp : ∀ c x, G c (x + p) = G c x
  hFs : ∀ a y, F a (w + h - a - y) = -F a y
  hGs : ∀ c y, G c (w + b - c - y) = -G c y
  hβ : ∀ x, G 0 (x + q) = G 0 x
  hβleast : ∀ t : ℤ, (∀ y, G 0 (y + t) = G 0 y) → (q : ℤ) ∣ t
  hF0 : ∀ x, ¬ x ≡ w [ZMOD q] → F 0 (x + q) = F 0 x
  horth0 : cv (zl q (mbar p q (F 0))) (zl q (G 0)) = 0
  hΛ : ∀ A ≤ Lmax, 2 * (q : ℤ) ≤ (p : ℤ) + w + 1 + h + b - A + 1
  hact : ∀ A ≤ Lmax, ∀ i j k : ℤ, i + j + k ≡ (w + h + b - A) [ZMOD p] → ¬ i ≡ w [ZMOD q] →
    ¬ k ≡ w [ZMOD q] →
    (LowRep p ((p : ℤ) + w + 1 + h + b - A) i ∨ LowRep p ((p : ℤ) + w + 1 + h + b - A) j ∨
      LowRep p ((p : ℤ) + w + 1 + h + b - A) k) →
    ∑ a ∈ Finset.range (A + 1), ysymZ (F a) (G (A - a)) i j k = 0
  hdp : d ∣ p
  x : ℕ
  hx0 : 0 < x
  hdx : d ∣ x
  hθx : F 0 (h + x) - mbar p q (F 0) (h + x) ≠ 0
  hxlow : ∀ A ≤ Lmax, LowRep p ((p : ℤ) + w + 1 + h + b - A) (h + x)
  hxΛ : ∀ A ≤ Lmax, (x : ℤ) ≤ ((p : ℤ) + w + 1 + h + b - A) + 1
  hgen : (d : ℤ) ∈ AddSubgroup.closure
    (insert (p : ℤ) {n : ℤ | 0 < n ∧ n < p ∧ F 0 (h + n) - mbar p q (F 0) (h + n) ≠ 0 ∧ (d : ℤ) ∣ n})

/-- From regularity of `F_a`, the mean equals the list off the gridded class (and everywhere if
`q ∤ a`). -/
theorem mbar_eq_of_reg [CharZero K] {p q : ℕ} (hq : 0 < q) (hqp : q ∣ p) (hp : 0 < p) {w h : ℤ}
    (hhw : h ≡ w [ZMOD q]) {f : ℤ → K} {a : ℕ}
    (hreg : ∀ x, ¬ SimultL q w ((a : ℤ) - h) x → f (x + q) = f x) :
    (∀ y, ¬ y ≡ w [ZMOD q] → mbar p q f y = f y) ∧
      (¬ q ∣ a → ∀ y, mbar p q f y = f y) := by
  have hper : ∀ y, (∀ t : ℕ, ¬ SimultL q w ((a : ℤ) - h) (y + t * q)) →
      mbar p q f y = f y := by
    intro y hy
    refine mbar_eq_of_periodic hq hqp hp fun t => ?_
    induction t with
    | zero => simp
    | succ t ih =>
      have := hreg _ (hy t)
      rw [show y + ((t + 1 : ℕ) : ℤ) * q = y + (t : ℤ) * q + q by push_cast; ring, this, ih]
  have hshift : ∀ (y : ℤ) (t : ℕ), y + t * q ≡ y [ZMOD q] := fun y t =>
    Int.modEq_iff_dvd.2 ⟨-(t : ℤ), by ring⟩
  refine ⟨fun y hy => hper y fun t hs => hy ((hshift y t).symm.trans hs.1), fun hqa y => ?_⟩
  refine hper y fun t hs => hqa ?_
  have d1 := Int.modEq_iff_dvd.1 hs.1
  have d2 := Int.modEq_iff_dvd.1 hs.2
  have d3 := Int.modEq_iff_dvd.1 hhw
  have e : (a : ℤ) = -(0 - (y + t * q + (a - h))) + (w - (y + t * q)) - (w - h) := by ring
  have hdv : (q : ℤ) ∣ (a : ℤ) := by
    rw [e]
    exact ((dvd_neg.2 d2).add d1).sub d3
  exact_mod_cast hdv

/-- **The induction of `lem:red-supply`.** -/
theorem red_induction [CharZero K] {p q d : ℕ} [NeZero q] {w h b : ℤ} {Lmax : ℕ}
    (E : RedAbs K p q d w h b Lmax) :
    ∀ A, A ≤ Lmax →
      (∀ x, ¬ SimultL q w ((A : ℤ) - h) x → E.F A (x + q) = E.F A x) ∧
      (∀ j, PrivB q w b A j → E.G A (j + d) = E.G A j) ∧
      cv (zl q (mbar p q (E.F A))) (zl q (E.G 0)) = 0 := by
  have hq : 0 < q := NeZero.pos q
  have hqpZ : (q : ℤ) ∣ p := by exact_mod_cast E.hqp
  have hqdZ : (q : ℤ) ∣ d := by exact_mod_cast E.hqd
  intro A
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    intro hA
    rcases Nat.eq_zero_or_pos A with rfl | hApos
    · refine ⟨fun x hx => ?_, fun j _ => per_of_dvd hqdZ E.hβ j, E.horth0⟩
      apply E.hF0
      intro hxw
      apply hx
      refine ⟨hxw, ?_⟩
      have d1 := Int.modEq_iff_dvd.1 hxw
      have d3 := Int.modEq_iff_dvd.1 E.hhw
      refine Int.modEq_iff_dvd.2 ?_
      have e : (0 : ℤ) - (x + (((0 : ℕ) : ℤ) - h)) = (w - x) + (h - w) + 0 := by push_cast; ring
      rw [e]
      exact (d1.add (dvd_neg.2 d3 |> fun h' => by simpa using h')).add (dvd_zero _)
    · -- the step
      have hp0 := E.hp0
      have hIH : ∀ a < A, (∀ x, ¬ SimultL q w ((a : ℤ) - h) x → E.F a (x + q) = E.F a x) ∧
          (∀ j, PrivB q w b a j → E.G a (j + d) = E.G a j) ∧
          cv (zl q (mbar p q (E.F a))) (zl q (E.G 0)) = 0 :=
        fun a ha => ih a ha (le_trans ha.le hA)
      set Fb : ℕ → ℤ → K := fun a => mbar p q (E.F a) with hFb
      set R : ℕ → ℤ → K := fun a y => E.F a y - Fb a y with hR
      have hmb := fun a (ha : a < A) => mbar_eq_of_reg hq E.hqp hp0 E.hhw (hIH a ha).1
      have hFbper : ∀ a x, Fb a (x + q) = Fb a x := fun a x => mbar_periodic hq E.hqp (E.hFp a) x
      have hβs : ∀ y, E.G 0 (w + b - y) = -E.G 0 y := fun y => by simpa using E.hGs 0 y
      have hβsum : ∑ d ∈ Finset.range q, E.G 0 d = 0 := by
        have h1 := sum_reflect hq E.hβ (w + b)
        have h2 : ∑ d ∈ Finset.range q, E.G 0 (w + b - d) = -∑ d ∈ Finset.range q, E.G 0 d := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun d _ => hβs d
        rw [h1] at h2
        have : (2 : K) * ∑ d ∈ Finset.range q, E.G 0 d = 0 := by linear_combination h2
        exact (mul_eq_zero.1 this).resolve_left two_ne_zero
      have hFbsum : ∀ a, ∑ d ∈ Finset.range q, Fb a d = 0 := fun a =>
        sum_mbar_eq_zero hq E.hqp (E.hFp a) (c := w + h - a) (E.hFs a)
      have hFbs : ∀ a y, Fb a (w + h - a - y) = -Fb a y := fun a y =>
        mbar_skew hq E.hqp (E.hFp a) (c := w + h - a) (E.hFs a) y
      have horth : ∀ a ∈ Finset.range A, cv (zl q (E.G 0)) (zl q (Fb a)) = 0 := fun a ha => by
        rw [cv_comm]; exact (hIH a (Finset.mem_range.1 ha)).2.2
      have hRw : ∀ a < A, ∀ y, ¬ y ≡ w [ZMOD q] → R a y = 0 := fun a ha y hy => by
        simp only [hR, hFb, (hmb a ha).1 y hy, sub_self]
      have hRq : ∀ a < A, ¬ q ∣ a → ∀ y, R a y = 0 := fun a ha hqa y => by
        simp only [hR, hFb, (hmb a ha).2 hqa y, sub_self]
      have hactA : ∀ i j k : ℤ, i + j + k ≡ (w + h + b - A) [ZMOD p] → ¬ i ≡ w [ZMOD q] →
          ¬ k ≡ w [ZMOD q] →
          (LowRep p ((p : ℤ) + w + 1 + h + b - A) i ∨ LowRep p ((p : ℤ) + w + 1 + h + b - A) j ∨
            LowRep p ((p : ℤ) + w + 1 + h + b - A) k) →
          (E.F A i * (E.G 0 j + E.G 0 k) + E.F A j * (E.G 0 i + E.G 0 k) +
            E.F A k * (E.G 0 i + E.G 0 j)) +
            ∑ a ∈ Finset.range A, ysymZ (fun y => Fb a y + R a y) (E.G (A - a)) i j k = 0 := by
        intro i j k h1 h2 h3 h4
        have := E.hact A hA i j k h1 h2 h3 h4
        rw [Finset.sum_range_succ, Nat.sub_self] at this
        have e : ∀ a, (fun y => Fb a y + R a y) = E.F a := fun a => by funext y; simp [hR]
        simp only [e]
        unfold ysymZ at this ⊢
        linear_combination this
      have hGlow : ∀ c, 0 < c → c < A → q ∣ A - c → ∀ j, PrivB q w b A j → E.G c (j + d) = E.G c j := by
        intro c hc0 hcA hqc j' hj'
        refine (hIH c hcA).2.1 j' ?_
        refine ⟨hj'.1, fun h0 => hj'.2 ?_⟩
        have hqc' : (q : ℤ) ∣ ((A : ℤ) - c) := by
          have : ((A - c : ℕ) : ℤ) = (A : ℤ) - c := by push_cast [Nat.cast_sub hcA.le]; ring
          rw [← this]; exact_mod_cast hqc
        refine Int.modEq_iff_dvd.2 ?_
        have d0 := Int.modEq_iff_dvd.1 h0
        have e : (0 : ℤ) - (j' + ((A : ℤ) - b)) = (0 - (j' + ((c : ℤ) - b))) - ((A : ℤ) - c) := by ring
        rw [e]
        exact d0.sub hqc'
      have hBIA : BlueIncrementVanishes q A w h R E.G (PrivB q w b A) :=
        blueIncrement_all (d := d) (x := E.x) h hp0 hq E.hqp hApos E.hhw (E.F A) (E.G 0) Fb R E.G
          (E.hFp A) E.hGp (fun c _ y => E.hGs c y) E.hβ hFbper hβsum hFbsum hRw hRq (E.hΛ A hA) hactA
          hGlow hqdZ
          E.hdp E.hdx E.hx0 E.hθx (E.hxlow A hA) (E.hxΛ A hA)
      have hFper : ∀ x, ¬ (q : ℤ) ∣ (w + b) - ((w + h + b - A) - x) → E.F A (x + q) = E.F A x := by
        intro x hxc
        exact red_F_periodic_all hp0 hq E.hqp w h b E.hhw (E.F A) (E.G 0) Fb R E.G (E.hFp A)
          E.hGp E.hGs E.hβ hβsum hβs E.hβleast hFbper hFbsum hFbs horth hRw hRq
          (E.hΛ A hA) hBIA hactA hxc
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        by_cases hxc : (q : ℤ) ∣ (w + b) - ((w + h + b - A) - x)
        · have hxc' : (q : ℤ) ∣ x + ((A : ℤ) - h) := by
            have e : (w + b) - ((w + h + b - A) - x) = x + ((A : ℤ) - h) := by ring
            rwa [e] at hxc
          have hxw : ¬ x ≡ w [ZMOD q] := fun hxw =>
            hx ⟨hxw, (Int.modEq_zero_iff_dvd).2 hxc'⟩
          have hxc2 : ¬ (q : ℤ) ∣ (w + b) - ((w + h + b - A) - ((w + h - A - x - q))) := by
            intro hd
            apply hxw
            have e : (w + b) - ((w + h + b - A) - ((w + h - A - x - q))) = w - x - q := by ring
            rw [e] at hd
            have : (q : ℤ) ∣ w - x := by
              have := dvd_add hd (dvd_refl (q : ℤ))
              rwa [sub_add_cancel] at this
            exact Int.modEq_iff_dvd.2 this
          have h1 := hFper _ hxc2
          have h2 := E.hFs A (x + q)
          have h3 := E.hFs A x
          rw [show w + h - A - x - q + q = w + h - A - x by ring] at h1
          rw [show w + h - (A : ℤ) - (x + q) = w + h - A - x - q by ring] at h2
          rw [h2, h3] at h1
          linear_combination h1
        · exact hFper x hxc
      · intro j hj
        have hPriv : ∀ j m : ℤ, (q : ℤ) ∣ m → (PrivB q w b A (j + m) ↔ PrivB q w b A j) := by
          intro j m hm
          have hm' : j + m ≡ j [ZMOD q] :=
            (Int.modEq_iff_dvd.2 (by rw [show j - (j + m) = -m by ring]; exact dvd_neg.2 hm))
          unfold PrivB
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨fun h => h1 (hm'.trans h), fun h => h2 ((hm'.add_right _).trans h)⟩
          · rintro ⟨h1, h2⟩
            exact ⟨fun h => h1 (hm'.symm.trans h), fun h => h2 ((hm'.symm.add_right _).trans h)⟩
        exact G_period_of_blueIncrement hApos hp0 w h E.hhw R E.G (PrivB q w b A) hPriv
          (E.hGp A) hGlow (fun n => R 0 (h + n)) (fun n => rfl) hqdZ hqpZ
          (fun n _ _ _ hdn => hqdZ.trans hdn) hBIA E.hgen hj
      · have hFsum' : ∀ a, ∑ r : ZMod q, zl q (Fb a) r = 0 := fun a => by
          rw [sum_zl_eq]; exact hFbsum a
        have hGsum' : ∀ c, ∑ r : ZMod q, zl q (mbar p q (E.G c)) r = 0 := fun c => by
          rw [sum_zl_eq]
          exact sum_mbar_eq_zero hq E.hqp (E.hGp c) (c := w + b - c) (E.hGs c)
        have hbt := bar_triple E.hqp w h b E.hhw (E.F A) (E.G 0) Fb R E.G E.hGp E.hGs hRw hRq
          hBIA hactA
        have hbar : ∀ i j k : ℤ, i + j + k ≡ (w + h + b - A) [ZMOD p] → ¬ TwoG q w i j k →
            (LowRep p ((p : ℤ) + w + 1 + h + b - A) i ∨ LowRep p ((p : ℤ) + w + 1 + h + b - A) j ∨
              LowRep p ((p : ℤ) + w + 1 + h + b - A) k) →
            Phi A (E.F A) (E.G 0) Fb (fun a => E.G (A - a)) i j k +
              Phi A (E.F A) (E.G 0) Fb (fun a => E.G (A - a)) j i k +
              Phi A (E.F A) (E.G 0) Fb (fun a => E.G (A - a)) k i j = 0 := by
          intro i j k hs h2 hlow
          set Φ : ℤ → ℤ → ℤ → K := Phi A (E.F A) (E.G 0) Fb (fun a => E.G (A - a)) with hΦ
          have hΦp : ∀ x y z, Φ x y z = Φ x z y := fun x y z => Phi_perm x y z
          by_cases hi : i ≡ w [ZMOD q]
          · have hj : ¬ j ≡ w [ZMOD q] := fun hj => h2 (Or.inl ⟨hi, hj⟩)
            have hk : ¬ k ≡ w [ZMOD q] := fun hk => h2 (Or.inr (Or.inl ⟨hi, hk⟩))
            have this : Φ j i k + Φ i j k + Φ k j i = 0 :=
              hbt j i k (by rw [show j + i + k = i + j + k by ring]; exact hs) hj trivial hk
                (by tauto)
            linear_combination this - hΦp k j i
          · by_cases hk : k ≡ w [ZMOD q]
            · have hj : ¬ j ≡ w [ZMOD q] := fun hj => h2 (Or.inr (Or.inr ⟨hj, hk⟩))
              have this : Φ i k j + Φ k i j + Φ j i k = 0 :=
                hbt i k j (by rw [show i + k + j = i + j + k by ring]; exact hs) hi trivial hj
                  (by tauto)
              linear_combination this - hΦp i k j
            · exact hbt i j k hs hi trivial hk hlow
        have hfsum : ∑ d ∈ Finset.range q, mbar p q (E.F A) d = 0 :=
          sum_mbar_eq_zero hq E.hqp (E.hFp A) (c := w + h - A) (E.hFs A)
        have hgsum : ∀ a, ∑ d ∈ Finset.range q, mbar p q (E.G (A - a)) d = 0 := fun a =>
          sum_mbar_eq_zero hq E.hqp (E.hGp _) (c := w + b - ((A - a : ℕ) : ℤ)) (E.hGs _)
        have hG0 : zl q (mbar p q (E.G 0)) = zl q (E.G 0) := by
          funext r
          unfold zl
          refine mbar_eq_of_periodic hq E.hqp hp0 fun t => ?_
          exact per_add_mul (F := E.G 0) (c := q) E.hβ _ t
        have hmeanA : ∀ i j l : ZMod q, i + j + l = ((w + h + b - A : ℤ) : ZMod q) →
            ∑ a ∈ Finset.range (A + 1),
              ysymG (zl q (mbar p q (E.F a))) (zl q (mbar p q (E.G (A - a)))) i j l = 0 := by
          intro i j l hs
          have hm := mean_identity (A := A) hp0 E.hqp (w := w) (S := w + h + b - A) (f := E.F A)
            (β := E.G 0) (Fb := Fb) (g := fun a => E.G (A - a)) (E.hFp A)
            (fun a x => E.hGp _ x) E.hβ hFbper (E.hΛ A hA) hbar hfsum hgsum hβsum hFbsum i j l hs
          rw [Finset.sum_range_succ, Nat.sub_self, hG0]
          unfold Mean at hm
          linear_combination hm
        have hid := cv_identity_of_mean A (fun a => zl q (Fb a))
          (fun c => zl q (mbar p q (E.G c))) hFsum' hGsum' ((w + h + b - A : ℤ) : ZMod q)
          hmeanA
        have := orth_propagate A (fun a => zl q (Fb a)) (fun c => zl q (mbar p q (E.G c))) hid
          (fun a ha => by rw [hG0]; exact (hIH a ha).2.2)
        rw [hG0] at this
        exact this

end SkewRestorationClock.Proper
