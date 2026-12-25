/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LagAssembly
import SkewExistenceAyb.Offsets.LagLanding
import SkewExistenceAyb.Layers.LateEntry
import SkewExistenceAyb.Offsets.LagStepWhole

/-!
# The replacements of `lem:lag-slice` from the data of `lem:late-extension`

At each grade the data of `subsec:earlier-grid` on the two arrays, before any change of variable,
gives `eq:paired-lag-error` at `H = t` and `eq:reflected-landing` at every `H`, and at `H < t`
it shows that the lists are whole.  What remains are the measured values of the lists away from
the omitted class, and the `p`-step of `Y` at `H > t`.

* `LateAt`: the late data at one grade.
* `Arrays.replaced_of_late`: the three cases of `Replaced`.
* `Arrays.lag_slice_of_late`: **`lem:lag-slice`** from these.
* `lateAt_of_words`: the late data of a coequal pair.
* `step_of_words`: the `p`-step at `H + e < p`.
-/

namespace SkewExistenceAyb.Offsets

open Finset SkewExistenceAyb.Layers SkewExistenceAyb.Classification SkewExistenceAyb.Boxes
  SkewExistenceAyb.Induction SkewExistenceAyb.History SkewGluing SkewRestorationClock.Words

variable {K : Type*} [Field K]

/-- The data of `lem:late-extension` on the arrays `X`, `Y` at grade `v`: the lag coefficient is
at `t`, the totals are `n - H`, `n`, the new total is `n + a`, and the grids, the earlier steps,
the probe and `eq:late-safe` hold.  The arrays vanish outside the box of the data. -/
def LateAt (b t n H p : ℕ) (a : ℤ) (X Y : ℕ → ℕ → K) (v : ℕ) : Prop :=
  ∃ S : LateCarrier K, S.Inputs ∧ S.X = X ∧ S.Y = Y ∧ S.b = b ∧ S.t = t ∧ S.H = H ∧
    S.p = p ∧ S.v = v ∧ S.m + S.H = n ∧ (S.R : ℤ) - S.H = a ∧
    (∀ i j, n + S.e < i ∨ n + S.e < j → X i j = 0 ∧ Y i j = 0)

/-- The measured values of the lists, away from the omitted class, at the positions which
fit. -/
structure MeasuredLists (b n : ℕ) (a : ℤ) (X : ℕ → ℕ → K) (F : ℕ → ℤ → K) : Prop where
  grade_zero : ∀ z, Admitted b n a z → z + a < n + max a 0 → arrayList X n a 0 z = F 0 z
  nonpositive : ∀ v < b, a + v ≤ 0 → ∀ z, Admitted b n a z → z + a + v < n + max a 0 →
    arrayList X n a v z = F v z
  /-- The literal zero is taken as the value of the cycle. -/
  at_zero : ∀ v < b, a + v < b → arrayList X n a v 0 = F v 0
  /-- The mirrored position is off `b`. -/
  regular : ∀ v < b, 0 < v → 0 < a + v → a + v < b → ∀ z, Admitted b n a z →
    z + a + v < n + max a 0 → ¬(b : ℤ) ∣ a + v + z → arrayList X n a v z = F v z

/-- On a box where the array vanishes outside, the extension of the data is `zEntry`. -/
private theorem ext_eq (S : LateCarrier K) (M : ℕ → ℕ → K) (n : ℕ) (nm : S.m + S.H = n)
    (box : ∀ i j, n + S.e < i ∨ n + S.e < j → M i j = 0) (u w : ℤ) :
    S.ext M u w = zEntry M u w := by
  unfold LateCarrier.ext zEntry
  by_cases c : 0 ≤ u ∧ 0 ≤ w
  swap
  · rw [ite_eq_right c, ite_eq_right fun d => c ⟨d.1, d.2.1⟩]
  rw [ite_eq_left c]
  split_ifs with d
  · rfl
  · exact (box _ _ (by omega)).symm

/-- What the late data at grade `v` gives: the list `W`, the old leading list and `Y'`, the
class where a difference can occur, `eq:reflected-landing`, and `eq:paired-lag-error`. -/
private structure Facts (b t n H p : ℕ) (a : ℤ) (X Y : ℕ → ℕ → K) (v : ℕ) : Prop where
  small : b ∣ H ∧ b ∣ n ∧ H + (b : ℤ) ≤ t ∨ b ∣ H ∧ b ∣ n ∧ t ≤ H
  /-- `H < t`: the lists take their value at zero on every date of the class. -/
  below : H < t → a + v < b → ∀ J : ℤ, 0 < J → J < n → (b : ℤ) ∣ J →
    arrayList X n a v J = arrayList X n a v 0
  /-- A difference forces the date `J = H + x` to be active, so `p ∣ n - J`. -/
  landing : ∀ J : ℤ, 0 < J → J < n → (b : ℤ) ∣ J →
    arrayList X n a v J ≠ arrayList X n a v 0 →
      zEntry X (n - J) (J - H) ≠ 0 ∧ (p : ℤ) ∣ n - J
  lagError : H = t → 0 < a + v → a + v < b → ∀ x, arrayLead X n t x ≠ 0 →
    zEntry Y n (t + (a + v)) = 0 →
      arrayList X n a v (t + x) - arrayList X n a v 0
        = -(arrayLead X n t x * zEntry Y (n - x) (x + t + (a + v))) / zEntry Y (n - t) t

private theorem facts [CharZero K] {b t n H p v : ℕ} {a : ℤ} {X Y : ℕ → ℕ → K}
    (h : LateAt b t n H p a X Y v) : Facts b t n H p a X Y v := by
  obtain ⟨S, hI, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nm, Ra, box⟩ := h
  have boxX := fun i j c => (box i j c).1
  have boxY := fun i j c => (box i j c).2
  have W : ∀ z, arrayList S.X n a S.v z = S.W z := by
    intro z
    unfold arrayList LateCarrier.W
    rw [ext_eq S S.X n nm boxX]
    congr 1 <;> omega
  have xx : ∀ j, S.xx 0 j = zEntry S.X (n - j) (j - S.H) := by
    intro j
    unfold LateCarrier.xx
    rw [ext_eq S S.X n nm boxX]
    congr 1 <;> omega
  have cC : ∀ (z : ℕ) (y : ℤ), S.cC z y = zEntry S.Y (n - y) (y + z) := by
    intro z y
    unfold LateCarrier.cC
    rw [ext_eq S S.Y n nm boxY]
    congr 1; omega
  obtain ⟨b0, bl, lP, ble, H0⟩ := S.small
  have bP : S.b ∣ S.P := S.hbl.trans S.hlP
  have bH : S.b ∣ S.H := S.hbl.trans S.hlH
  have bn : S.b ∣ n := nm ▸ Nat.dvd_add (bP.trans (S.hPp.trans S.hpm)) bH
  have unsafe_of : ∀ J : ℤ, 0 < J → J < n → (S.b : ℤ) ∣ J → S.W J ≠ S.W 0 →
      (S.late hI).Unsafe J := by
    intro J J0 Jn bJ ne
    have Jm : J < (S.m : ℤ) + S.H := by omega
    exact ⟨J0, Jm, by_contra fun c => ne (hI.safe J J0 Jm bJ c)⟩
  refine ⟨?_, fun Ht ab J J0 Jn bJ => ?_, fun J J0 Jn bJ ne => ?_, fun Ht av ab x ln row => ?_⟩
  · by_cases c : S.H < S.t
    · have lH : S.l ∣ S.t - S.H := Nat.dvd_sub S.hlt S.hlH
      have := Nat.le_of_dvd (by omega) lH
      exact Or.inl ⟨bH, bn, by omega⟩
    · exact Or.inr ⟨bH, bn, by omega⟩
  · rw [W, W]
    by_contra ne
    have hJ := unsafe_of J J0 Jn bJ ne
    -- below the lag every older list of the residual vanishes
    have lH : S.l ∣ S.t - S.H := Nat.dvd_sub S.hlt S.hlH
    have lle := Nat.le_of_dvd (by omega) lH
    have Δt : S.R + S.v < S.t := by omega
    have P0 : 0 < S.P := lt_of_lt_of_le b0 ble
    have jI : (S.j₀ : ℤ) < (S.m : ℤ) + S.H - J := by
      have h1 := (Late.Unsafe.facts hJ).2.1
      have h2 : S.j₀ < S.P := by
        have := S.htl
        rcases hI.probe with ⟨e0, -⟩ | ⟨e0, -⟩ <;> omega
      change (S.P : ℤ) ≤ (S.m : ℤ) + S.H - J at h1
      omega
    have res := (S.late hI).residual J hJ S.j₀ (by
      change (S.P : ℤ) ∣ (S.j₀ : ℤ) - S.j₀
      rw [sub_self]; exact dvd_zero _) (by positivity) jI
    change S.β * (S.W J - S.W 0) + ∑ w ∈ range S.R, S.xx w J *
      (S.cC (S.R + S.v - w) S.j₀ - S.cC (S.R + S.v - w) (S.j₀ + J - S.H + w)) = 0 at res
    have zero : ∑ w ∈ range S.R, S.xx w J *
        (S.cC (S.R + S.v - w) S.j₀ - S.cC (S.R + S.v - w) (S.j₀ + J - S.H + w)) = 0 := by
      refine sum_eq_zero fun w hw => ?_
      rw [mem_range] at hw
      by_cases c : S.xx w J = 0
      · rw [c, zero_mul]
      obtain ⟨-, Pw, -⟩ := S.x_supp w hw J c
      have vanish : ∀ y, S.cC (S.R + S.v - w) y = 0 := by
        intro y
        by_contra c'
        have lz := (S.cC_early _ (by omega) y c').2
        apply S.Δ_not_dvd
        have := Nat.dvd_add (S.hbl.trans lz) (bP.trans Pw)
        rw [Nat.sub_add_cancel (by omega)] at this
        exact_mod_cast this
      rw [vanish, vanish, sub_self, mul_zero]
    rw [zero, add_zero] at res
    exact ne (sub_eq_zero.1 ((mul_eq_zero.1 res).resolve_left hI.hβ))
  · rw [W, W] at ne
    have hJ := unsafe_of J J0 Jn bJ ne
    have x0 : S.xx 0 J ≠ 0 := active_of_ne (S.late hI) hJ ne
    refine ⟨xx J ▸ x0, ?_⟩
    have px := (S.x_lead J x0).1
    have pm : (S.p : ℤ) ∣ S.m := Int.natCast_dvd_natCast.2 S.hpm
    have := dvd_sub pm px
    rwa [show (S.m : ℤ) - (J - S.H) = n - J by omega] at this
  · have x' : S.xx 0 (S.t + x) = arrayLead S.X n S.t x := by
      rw [xx]
      unfold arrayLead
      congr 1 <;> omega
    have x0 : S.xx 0 (S.t + x) ≠ 0 := x' ▸ ln
    obtain ⟨Px, -, -⟩ := S.x_supp 0 (by have := S.hRe; omega) _ x0
    obtain ⟨u, v', hu, hv', -, -, ne'⟩ := S.ext_ne x0
    have J0 : (0 : ℤ) < S.t + x := by
      have := S.ht
      omega
    have Jm : (S.t : ℤ) + x < (S.m : ℤ) + S.H := by
      have u0 : u ≠ 0 := fun c => ne' (by rw [c, S.X_row])
      omega
    have hJ : (S.late hI).Unsafe (S.t + x) :=
      ⟨J0, Jm, by change (S.P : ℤ) ∣ (S.t : ℤ) + x - S.H; rwa [Ht] at Px ⊢⟩
    have probe : S.j₀ = 0 := by
      rcases hI.probe with ⟨e0, -⟩ | ⟨-, c, -⟩
      · exact e0
      · exact absurd (by rw [Ht, sub_self]; exact dvd_zero _) c
    have Δ : ((S.R + S.v : ℕ) : ℤ) = S.t + (a + S.v) := by push_cast; omega
    have zero : S.cC (S.R + S.v) 0 = 0 := by
      rw [cC, Δ, sub_zero, zero_add]
      exact row
    have hu' : S.R + S.v < S.H + S.P := by omega
    have err := lag_error (S.late hI) Ht probe hu' zero hJ
    change S.W (S.t + x) - S.W 0
      = -(S.xx 0 (S.t + x) * S.cC (S.R + S.v) (S.t + x - S.H)) / S.cC 0 S.t at err
    rw [W, W, err, x', cC, cC, Δ, show (S.t : ℤ) + x - S.H = x by omega]
    congr 4
    ring

namespace Arrays

variable {d b t n N s H p : ℕ} {a : ℤ} {X Y : ℕ → ℕ → K} {F : ℕ → ℤ → K}

/-- **The three replacements from the late data.**  The measured lists and, at each positive
grade with `0 < a + v < b`, the data of `lem:late-extension` give `Replaced`: whole lists for
`H < t`, `eq:paired-lag-error` for `H = t`, `eq:reflected-landing` for `H > t`.  The old layers
and the post row are needed at `H = t`, the `p`-step of `Y` at `H > t`. -/
theorem replaced_of_late [CharZero K] (h : Arrays d b t n N a X Y) (sb : s + d ≤ b)
    (periodic : ∀ v x, F v (x + b) = F v x) (odd : ∀ v x, F v x = -F v (-a - v - x))
    (lists : MeasuredLists b n a X F)
    (late : ∀ v < b, 0 < v → 0 < a + v → a + v < b → LateAt b t n H p a X Y v)
    (tie : H = t → Arrays.Tie b t n X Y ∧
      ∀ α : ℕ, 0 < α → α < b → zEntry Y n (t + α) = 0)
    (step : t < H → ∀ α ≤ s, ∀ i i' : ℤ, Admitted b n a i → Admitted b n a i' →
      i + i' + t + α ≤ n + max (-a) 0 → (p : ℤ) ∣ i' - (n - t - α - i) →
        zEntry Y (n - i') (i' + t + α)
        = zEntry Y (n - (n - t - α - i)) ((n - t - α - i) + t + α)) :
    Replaced d b t n s a X Y F := by
  have d0 := h.d_pos
  have al := h.a_lt
  have ag := h.a_gt
  have range : ∀ v : ℕ, v ≤ s ∨ a + v ≤ s → v < b ∧ a + v < b := by
    intro v c
    omega
  -- a difference, read at the mirrored date
  have reflect : ∀ v : ℕ, v < b → 0 < v → 0 < a + v → a + v < b → ∀ k, Admitted b n a k →
      k + a + v < n + max a 0 → arrayList X n a v k ≠ F v k → b ∣ n →
        0 < (n : ℤ) - a - v - k ∧ (n : ℤ) - a - v - k < n ∧ (b : ℤ) ∣ n - a - v - k ∧
          arrayList X n a v (n - a - v - k) ≠ arrayList X n a v 0 := by
    intro v vb v0 av ab k hk kf ne bn
    have bk : (b : ℤ) ∣ a + v + k := by_contra fun c => ne (lists.regular v vb v0 av ab k hk kf c)
    have skew : arrayList X n a v k = -arrayList X n a v (n - a - v - k) := by
      unfold arrayList
      rw [zEntry_skew h.X_skew]
      congr 2 <;> ring
    have cyc : F v k = -arrayList X n a v 0 := by
      rw [odd v k, lists.at_zero v vb ab, neg_inj]
      obtain ⟨c, hc⟩ := bk
      have per : Function.Periodic (F v) (b : ℤ) := periodic v
      rw [show -a - (v : ℤ) - k = 0 + (-c) * b by
        rw [neg_mul, mul_comm, ← hc]; ring]
      exact per.int_mul (-c) 0
    have ne' : arrayList X n a v (n - a - v - k) ≠ arrayList X n a v 0 := fun e =>
      ne (by rw [skew, cyc, e])
    have bJ : (b : ℤ) ∣ n - a - v - k := by
      have := dvd_sub (Int.natCast_dvd_natCast.2 bn) bk
      rwa [show (n : ℤ) - (a + v + k) = n - a - v - k by ring] at this
    have kn := hk.2.1
    have J0 : 0 ≤ (n : ℤ) - a - v - k := by
      by_contra c
      have := Int.le_of_dvd (by omega) ((dvd_neg (α := ℤ)).2 bJ)
      omega
    have J0' : (n : ℤ) - a - v - k ≠ 0 := fun c => ne' (by rw [c])
    have Jn : (n : ℤ) - a - v - k < n := by
      rcases hk.1 with c | c <;> omega
    exact ⟨by omega, Jn, bJ, ne'⟩
  rcases lt_trichotomy H t with Ht | Ht | Ht
  · refine .whole fun v vs k hk kf => ?_
    obtain ⟨vb, ab⟩ := range v (Or.inl vs)
    by_cases v0 : v = 0
    · subst v0; exact lists.grade_zero k hk (by rwa [Nat.cast_zero, add_zero] at kf)
    by_cases av : a + v ≤ 0
    · exact lists.nonpositive v vb av k hk kf
    have f := facts (late v vb (by omega) (by omega) ab)
    have bn : b ∣ n := by rcases f.small with c | c <;> exact c.2.1
    by_contra ne
    obtain ⟨J0, Jn, bJ, ne'⟩ := reflect v vb (by omega) (by omega) ab k hk kf ne bn
    exact ne' (f.below Ht ab _ J0 Jn bJ)
  · obtain ⟨T, row⟩ := tie Ht
    have whole : ∀ v : ℕ, v ≤ s ∨ a + v ≤ s → ∀ z, Admitted b n a z →
        z + a + v < n + max a 0 → z ≠ 0 →
        arrayLead X n t (n - t - z - a - v) = 0 → arrayList X n a v z = F v z := by
      intro v c z hz zf _ ln
      obtain ⟨vb, ab⟩ := range v c
      by_cases v0 : v = 0
      · subst v0; exact lists.grade_zero z hz (by rwa [Nat.cast_zero, add_zero] at zf)
      by_cases av : a + v ≤ 0
      · exact lists.nonpositive v vb av z hz zf
      have f := facts (late v vb (by omega) (by omega) ab)
      have bn : b ∣ n := by rcases f.small with c | c <;> exact c.2.1
      by_contra ne
      obtain ⟨J0, Jn, bJ, ne'⟩ := reflect v vb (by omega) (by omega) ab z hz zf ne bn
      refine (f.landing _ J0 Jn bJ ne').1 ?_
      unfold arrayLead at ln
      rw [← ln, Ht]
      congr 1 <;> ring
    refine .paired T (zEntry Y (n - t) t) whole
      (fun v vs => lists.at_zero v (range v (Or.inl vs)).1 (range v (Or.inl vs)).2) lists.grade_zero
      (fun v vs => lists.nonpositive v (range v (Or.inl vs)).1) (fun v vs v0 av x ln => ?_)
    obtain ⟨vb, ab⟩ := range v (Or.inl vs)
    have cast : (((a + v).toNat : ℕ) : ℤ) = a + v := Int.toNat_of_nonneg av.le
    rw [cast]
    refine (facts (late v vb v0 av ab)).lagError Ht av ab x ln ?_
    have := row (a + v).toNat (by omega) (by omega)
    rwa [cast] at this
  · refine .reflected p (fun v vs k hk kf ne => ?_) (step Ht)
    obtain ⟨vb, ab⟩ := range v (Or.inl vs)
    have v0 : v ≠ 0 := fun c => ne (by
      subst c
      exact lists.grade_zero k hk (by rwa [Nat.cast_zero, add_zero] at kf))
    have av : 0 < a + v := by
      by_contra c
      exact ne (lists.nonpositive v vb (by omega) k hk kf)
    have f := facts (late v vb (by omega) av ab)
    have bn : b ∣ n := by rcases f.small with c | c <;> exact c.2.1
    obtain ⟨J0, Jn, bJ, ne'⟩ := reflect v vb (by omega) av ab k hk kf ne bn
    have := (f.landing _ J0 Jn bJ ne').2
    rwa [show (n : ℤ) - (n - a - v - k) = a + v + k by ring] at this

/-- **`lem:lag-slice`** from the arrays, the measured cycles and the late data. -/
theorem lag_slice_of_late [CharZero K] (h : Arrays d b t n N a X Y) (room : t + 4 * b ≤ n)
    (lag : ∀ α : ℕ, α + d ≤ b → ∀ x y : ℤ, x + y = (n : ℤ) + t + α → x < t →
      zEntry Y x y = 0)
    (post : ∀ α : ℕ, α + d ≤ b → ∀ x y : ℤ, x + y = (n : ℤ) + t + α → (t : ℤ) < x →
      x < t + b → zEntry Y x y = 0)
    (periodic : ∀ v x, F v (x + b) = F v x) (lead_periodic : ∀ x, F 0 (x + d) = F 0 x)
    (least : ∀ p : ℤ, (∀ x, F 0 (x + p) = F 0 x) → (d : ℤ) ∣ p)
    (odd : ∀ v x, F v x = -F v (-a - v - x)) (blank : ∀ x, 0 ≤ x → x ≤ -a → F 0 x = 0)
    (zero : ∀ i : ℤ, ¬(b : ℤ) ∣ i → zEntry Y (n - i) (i + t) ≠ 0 → (d : ℤ) ∣ i)
    (lists : MeasuredLists b n a X F)
    (late : ∀ v < b, 0 < v → 0 < a + v → a + v < b → LateAt b t n H p a X Y v)
    (tie : H = t → Arrays.Tie b t n X Y ∧
      ∀ α : ℕ, 0 < α → α < b → zEntry Y n (t + α) = 0)
    (step : t < H → ∀ s : ℕ, s + d ≤ b → ∀ α ≤ s, ∀ i i' : ℤ, Admitted b n a i →
      Admitted b n a i' → i + i' + t + α ≤ n + max (-a) 0 → (p : ℤ) ∣ i' - (n - t - α - i) →
        zEntry Y (n - i') (i' + t + α)
        = zEntry Y (n - (n - t - α - i)) ((n - t - α - i) + t + α))
    (g : LagData.Grows F a d b b) {i : ℤ} (ne : zEntry Y (n - i) (i + t) ≠ 0) :
    (b : ℤ) ∣ (n : ℤ) - i ∧ (b : ℤ) ∣ i + t :=
  h.lag_slice room lag post periodic lead_periodic least odd blank zero
    (fun s _ sb => h.replaced_of_late sb periodic odd lists late tie fun c => step c s sb) g ne

end Arrays

/-- **The late data of two words**: at an entry with totals `m < n = m + H`, under the
hypotheses of `lem:late-extension`. -/
theorem lateAt_of_words {F B : Diagram} {N m H e b l P p t Q R v n t₀ D q₀ l₀ : ℕ}
    {h : Coequal F B N} {W : ℤ → HField} (data : Entry h m n Q t₀ D q₀) (hn : n = m + H)
    (lead : LeadingData h m n p l₀ W) (pQ : p ∣ Q) (room : 2 * Q + p ≤ m)
    (A : LateHyps (ent h.xM) (ent h.turn.xM) N m H e b l P p t Q R v) (j₀ : ℕ) (β : HField)
    (hyps : (lateCarrier data hn lead pQ room .refl A j₀ β).Inputs) {a : ℤ} (ha : (R : ℤ) - H = a) :
    LateAt b t n H p a (ent h.xM) (ent h.turn.xM) v := by
  refine ⟨lateCarrier data hn lead pQ room .refl A j₀ β, hyps, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hn.symm, ha, fun i j c => ?_⟩
  change n + e < i ∨ n + e < j at c
  have := A.span
  constructor <;>
  · unfold ent
    exact dite_eq_right (by omega)

/-- **The `p`-step of `Y` at `H + e < p`**, in the form used by `replaced_of_late`: from two
words, with `X` on `p ℤ²` through total `m + t + s` and no total `n + t + α` on `p`. -/
theorem step_of_words {F B : Diagram} {N m n Q t₀ D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField} (data : Entry h m n Q t₀ D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (pre : Prepared h m Q p X Y) (mn : m < n) (nN : n ≤ N) (short : N < m + p)
    {t s b : ℕ} {a : ℤ} (t0 : 0 < t) (aT : a < t) (aN : (n : ℤ) + max a 0 ≤ N) (aN' :
      (n : ℤ) - a ≤ N)
    (ts : t + s < p)
    (grid : ∀ u u', u + u' ≤ m + (t + s) → X u u' ≠ 0 → p ∣ u ∧ p ∣ u')
    (offN : ∀ α ≤ s, ¬p ∣ n + (t + α)) :
    ∀ α ≤ s, ∀ i i' : ℤ, Admitted b n a i → Admitted b n a i' →
      i + i' + t + α ≤ n + max (-a) 0 → (p : ℤ) ∣ i' - (n - t - α - i) →
        zEntry Y (n - i') (i' + t + α)
        = zEntry Y (n - (n - t - α - i)) ((n - t - α - i) + t + α) := by
  intro α αs i i' hi hi' fit cong
  have pos : ∀ u w : ℤ, Admitted b n a u → Admitted b n a w → u + w + t + α ≤ n + max (-a) 0 →
      0 < u + t + α ∧ u + t + α ≤ N ∧ 0 < (n : ℤ) - u ∧ (n : ℤ) - u ≤ N := by
    intro u w hu hw e
    have := hu.2.1
    have ulo := hu.1
    have wlo := hw.1
    rcases le_total a 0 with c | c
    · rw [max_eq_right c] at ulo wlo aN
      rw [max_eq_left (by omega : (0 : ℤ) ≤ -a)] at e
      omega
    · rw [max_eq_left c] at ulo wlo aN
      rw [max_eq_right (by omega : -a ≤ (0 : ℤ))] at e
      omega
  obtain ⟨i0, iN, i1, i2⟩ := pos i i' hi hi' fit
  obtain ⟨j0, jN, j1, j2⟩ := pos i' i hi' hi (by rwa [add_comm i'])
  have c := yCancel data LD pQ low pre mn nN short (T := t) (α := α) (by omega) (offN α αs)
    (fun u u' le => grid u u' (by omega)) cong i0 iN i1 i2 j0 jN j1 j2
  change zEntry Y (n - i) (i + t + α) + zEntry Y (n - i') (i' + t + α) = 0 at c
  have skew := zEntry_skew (arrayFacts data pre).Y_skew ((n : ℤ) - i) (i + t + α)
  rw [show (n : ℤ) - (n - t - α - i) = i + t + α by ring,
    show (n : ℤ) - t - α - i + t + α = n - i by ring]
  linear_combination c - skew

/-- **Non-vacuity of `replaced_of_late`** at `H = t`, on the arrays of the instance of
`lem:late-extension`: `d = 1`, `b = t = H = 2`, `n = 14`, `a = 0`, cycles zero, the late data at
grade `1`, with a nonzero old leading value and a nonzero `Y`. -/
theorem replaced_of_late_witness :
    ∃ X Y : ℕ → ℕ → ℚ, Arrays 1 2 2 14 15 0 X Y ∧ MeasuredLists 2 14 0 X (fun _ _ => 0) ∧
      (∀ v : ℕ, v < 2 → 0 < v → 0 < (0 : ℤ) + v → (0 : ℤ) + v < (2 : ℕ) →
        LateAt 2 2 14 2 4 0 X Y v) ∧
      (Arrays.Tie 2 2 14 X Y ∧ ∀ α : ℕ, 0 < α → α < 2 → zEntry Y 14 (2 + α) = 0) ∧
      arrayLead X 14 2 4 ≠ 0 ∧ Y 12 2 ≠ 0 := by
  set S := LateCarrierWitness.carrier with hS
  have X_eq : ∀ i j : ℕ, S.X i j
      = (((if i + j = 12 then (if i = 8 then 1 else if i = 4 then -1 else 0) else 0) : ℤ) : ℚ) :=
    fun _ _ => rfl
  have Y_eq : ∀ i j : ℕ, S.Y i j
      = (((if i + j = 14 ∧ 0 < j ∧ j < 14 then
          (if j % 4 = 0 then 1 else if j % 4 = 2 then -1 else 0) else 0) : ℤ) : ℚ) :=
    fun _ _ => rfl
  have X0 : ∀ i j : ℕ, i + j ≠ 12 → S.X i j = 0 := fun i j c => by
    rw [X_eq, ite_eq_right c, Int.cast_zero]
  have Y0 : ∀ i j : ℕ, i + j ≠ 14 → S.Y i j = 0 := fun i j c => by
    rw [Y_eq, ite_eq_right fun d => c d.1, Int.cast_zero]
  have Xne : ∀ i j : ℕ, S.X i j ≠ 0 → i + j = 12 ∧ (i = 8 ∨ i = 4) := by
    intro i j c
    rw [X_eq] at c
    split_ifs at c with h1 h2 h3
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr h3⟩
    · exact absurd Int.cast_zero c
    · exact absurd Int.cast_zero c
  have Yne : ∀ i j : ℕ, S.Y i j ≠ 0 → i + j = 14 ∧ j % 2 = 0 := by
    intro i j c
    rw [Y_eq] at c
    split_ifs at c with h1 h2 h3
    · exact ⟨h1.1, by omega⟩
    · exact ⟨h1.1, by omega⟩
    · exact absurd Int.cast_zero c
    · exact absurd Int.cast_zero c
  have lists : ∀ (v : ℕ) (z : ℤ), arrayList S.X 14 0 v z = 0 := by
    intro v z
    unfold arrayList zEntry
    split_ifs with c
    · exact X0 _ _ (by omega)
    · rfl
  refine ⟨S.X, S.Y, ?_, ⟨fun z _ _ => lists 0 z, fun v _ _ z _ _ => lists v z, fun v _ _ => lists
    v 0,
    fun v _ _ _ _ z _ _ _ => lists v z⟩, fun v v2 v0 _ _ => ?_, ⟨?_, fun α a0 a2 => ?_⟩, ?_, ?_⟩
  · refine ⟨S.X_skew, S.Y_skew, S.X_row,
      fun x hx y hy z hz => S.polarized x hx y hy z hz, by norm_num, by norm_num, by norm_num,
      by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
      fun x y c => Y0 x y (by omega), fun x y _ y2 => ?_, fun x y _ c => ?_, fun x r _ c => ?_⟩
    · by_contra c
      obtain ⟨c1, c2⟩ := Yne x y c
      have y0 : y = 0 := by omega
      subst y0
      rw [Y_eq, ite_eq_right (by omega), Int.cast_zero] at c
      exact c rfl
    · have := Yne x y c
      omega
    · have := Xne x r c
      omega
  · have v1 : v = 1 := by omega
    subst v1
    refine ⟨S, LateCarrierWitness.inputs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      show ((2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = 0 by norm_num, fun i j c => ?_⟩
    change 14 + 1 < i ∨ 14 + 1 < j at c
    exact ⟨X0 i j (by omega), Y0 i j (by omega)⟩
  · refine ⟨fun x r c => X0 x r (by omega), fun x r c1 c2 => X0 x r (by omega),
      fun x r c ne => ?_, fun x y c1 c2 => Y0 x y (by omega)⟩
    have := Xne x r ne
    omega
  · have e : α = 1 := by omega
    subst e
    exact (zEntry_nat S.Y 14 3).trans (Y0 14 3 (by norm_num))
  · change zEntry S.X 8 4 ≠ 0
    rw [show zEntry S.X 8 4 = S.X 8 4 from zEntry_nat S.X 8 4, X_eq]
    norm_num
  · rw [Y_eq]
    norm_num

end SkewExistenceAyb.Offsets
