/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.Unknown
import SkewExistenceAyb.Clocks.Tables

/-!
# `eq:unknown-mean` from the two histories

`eq:higher-histories` at the total `α + β`, on the representatives of `eq:inactive-window`, gives
the equation on a cycle from which `eq:unknown-mean`, the step of the unknown list and the cyclic
equation of the completed profiles follow.
-/

namespace SkewExistenceAyb.ChangeWords

open Finset

variable {K : Type*} [Field K] {n g : ℕ} [NeZero n] [NeZero g]

/-- The representative of `x` in `[s, s + n)`. -/
def rep (s : ℤ) (x : ZMod n) : ℤ := s + ((x.val : ℤ) - s) % n

theorem rep_bounds (s : ℤ) (x : ZMod n) : s ≤ rep s x ∧ rep s x ≤ s + n - 1 := by
  have n0 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h0 := Int.emod_nonneg ((x.val : ℤ) - s) n0.ne'
  have h1 := Int.emod_lt_of_pos ((x.val : ℤ) - s) n0
  unfold rep
  omega

@[simp] theorem rep_cast (s : ℤ) (x : ZMod n) : ((rep s x : ℤ) : ZMod n) = x := by
  simp [rep]

omit [NeZero n] [NeZero g] in
theorem midSum_diagonal (U V : ℤ → ℤ → K) {hU hV α β i j l : ℤ} (ha : -hU ≤ α) (hb : -hV ≤ β) :
    midSum U V hU hV (α + β) α β i j l = U α i * (V β j + V β l) := by
  have e : (Icc (-hU) (α + β + hV)).filter (fun u => α ≤ u ∧ u ≤ α + β - β) = {α} := by
    ext u
    simp only [mem_filter, mem_Icc, mem_singleton]
    omega
  rw [midSum, e, sum_singleton, add_sub_cancel_left]

/-- **The first failure on each side.**  `U`, `V` are the two tables with the skew reflection at
`M₀`; `α`, `β` the ages of the first failures.  Below these ages both exponents are on `g`.  On
the fitted sites `[lo, hi]` the list of age `α` is `F` off its simultaneous sites, the list of age
`β` is the profile `P` of least period `g` off its own, and the older partners are the cyclic lists
`Uc`, `Vc` at private sites.  The window of `eq:inactive-window`
is `[HX, HX + n)` for the first leg and `(B, B + n]` for the second.  Then `F` is `Fc` off the
simultaneous class, `Fc` is odd, and `Fc`, `P` satisfy the cyclic equation on every triple. -/
theorem completion_of_histories [CharZero K] (h : g ∣ n) (U V : ℤ → ℤ → K)
    {M₀ hU hV α β HX B lo hi : ℤ} (ha : -hU ≤ α) (hb : -hV ≤ β) (hM : (g : ℤ) ∣ M₀)
    (lo1 : lo ≤ HX) (lo2 : lo ≤ B + 1) (lo3 : lo ≤ M₀ - (α + β) - (HX + n - 1) - (B + n))
    (hi1 : HX + n - 1 ≤ hi) (hi2 : B + n ≤ hi) (hi3 : M₀ - (α + β) - HX - (B + 1) ≤ hi)
    (reflU : ∀ u i, U u i = -U u (M₀ - u - i)) (reflV : ∀ v i, V v i = -V v (M₀ - v - i))
    (cyclic : ∀ i j l : ℤ, lo ≤ i → i ≤ hi → lo ≤ j → j ≤ hi → lo ≤ l → l ≤ hi →
      i + j + l = M₀ - (α + β) →
      let S := pairSum U V hU hV (α + β)
      (S i j + S i l) + (S j l + S j i) + (S l i + S l j) = 0)
    (gridU : ∀ u < α, ∀ x, U u x ≠ 0 → (g : ℤ) ∣ x ∧ (g : ℤ) ∣ u)
    (gridV : ∀ v < β, ∀ x, V v x ≠ 0 → (g : ℤ) ∣ x ∧ (g : ℤ) ∣ v)
    (F : ZMod n → K) (Uc Vc : ℤ → ZMod n → K) (P : ZMod g → K)
    (valF : ∀ x : ℤ, lo ≤ x → x ≤ hi → ¬((g : ℤ) ∣ x ∧ (g : ℤ) ∣ x + α) → U α x = F x)
    (valP : ∀ x : ℤ, lo ≤ x → x ≤ hi → ¬((g : ℤ) ∣ x ∧ (g : ℤ) ∣ x + β) → V β x = P x)
    (valU : ∀ w, α < w → ∀ x : ℤ, lo ≤ x → x ≤ hi → ¬(g : ℤ) ∣ x → U w x = Uc w x)
    (valV : ∀ w, β < w → ∀ x : ℤ, lo ≤ x → x ≤ hi → ¬(g : ℤ) ∣ x → V w x = Vc w x)
    (oddU : ∀ w x, ZMod.castHom h (ZMod g) x ≠ 0 → Uc w x = -Uc w ((M₀ - w : ℤ) - x))
    (oddV : ∀ w x, ZMod.castHom h (ZMod g) x ≠ 0 → Vc w x = -Vc w ((M₀ - w : ℤ) - x))
    (oddF : ∀ x, ZMod.castHom h (ZMod g) x ≠ 0 → F x = -F ((M₀ : ZMod n) - (α : ZMod n) - x))
    (Podd : ∀ y, P y = -P (-(β : ZMod g) - y))
    (least : ∀ s, (∀ y, P (y + s) = P y) → s = 0) :
    ∃ Fc : ZMod g → K,
      (∀ x, ¬(ZMod.castHom h (ZMod g) x = 0 ∧ ZMod.castHom h (ZMod g) x + (α : ZMod g) = 0) →
        F x = Fc (ZMod.castHom h (ZMod g) x)) ∧
      (∀ y, Fc y = -Fc (-(α : ZMod g) - y)) ∧
      ∀ x y z, x + y + z = -(α : ZMod g) - (β : ZMod g) → cyc Fc P x y z = 0 := by
  set π := ZMod.castHom h (ZMod g) with hπ
  have πint : ∀ x : ℤ, π (x : ZMod n) = (x : ZMod g) := fun x => map_intCast π x
  have dvd : ∀ x : ℤ, (g : ℤ) ∣ x ↔ π (x : ZMod n) = 0 := fun x => by
    rw [πint, ZMod.intCast_zmod_eq_zero_iff_dvd]
  set lam := α + β with hlam
  set S := (Icc (-hU) (lam + hV)).filter (· < α) with hS
  set T := (Icc (-hV) (lam + hU)).filter (fun v => v < β ∧ v ≤ lam - α) with hT
  set O : ZMod n → ZMod n → K := fun i j =>
    ∑ u ∈ S, U u (rep HX i) * (Vc (lam - u) j - Vc (lam - u) (j + (i + (u : ZMod n))))
      + ∑ v ∈ T, V v (rep HX i) * (Uc (lam - v) j - Uc (lam - v) (j + (i + (v : ZMod n))))
    with hO
  have gridded : ∀ (x : ZMod n) (u : ℤ), (g : ℤ) ∣ rep HX x → (g : ℤ) ∣ u →
      π x = 0 ∧ π (u : ZMod n) = 0 := by
    intro x u hx hu
    rw [dvd, rep_cast] at hx
    exact ⟨hx, (dvd u).1 hu⟩
  have mean : ∀ i j, π j ≠ 0 → ∑ t ∈ grid h, O i (j + t) = 0 := by
    intro i j _
    simp only [hO]
    rw [sum_add_distrib,
      older_mean h S (fun u x => U u (rep HX x)) (fun u => Vc (lam - u)) (fun u => (u : ZMod n))
        (fun u hu x nz => ?_) i j,
      older_mean h T (fun v x => V v (rep HX x)) (fun v => Uc (lam - v)) (fun v => (v : ZMod n))
        (fun v hv x nz => ?_) i j, add_zero]
    · rw [hT, mem_filter] at hv
      obtain ⟨a, b⟩ := gridV v hv.2.1 _ nz
      exact gridded x v a b
    · rw [hS, mem_filter] at hu
      obtain ⟨a, b⟩ := gridU u hu.2 _ nz
      exact gridded x u a b
  have dvd2 : ∀ x γ : ℤ, ((g : ℤ) ∣ x ∧ (g : ℤ) ∣ x + γ) ↔
      (π (x : ZMod n) = 0 ∧ π (x : ZMod n) + (γ : ZMod g) = 0) := by
    intro x γ
    rw [dvd, dvd, Int.cast_add, map_add, πint γ]
  set Q : ZMod n → K := fun x => V β (rep HX x) with hQ
  set F' : ZMod n → K := fun x =>
    if π x = 0 ∧ π x + (α : ZMod g) = 0 then U α (rep HX x) else F x with hF'
  have F'off : ∀ x, ¬(π x = 0 ∧ π x + (α : ZMod g) = 0) → F' x = F x := fun x ns => by
    simp only [hF', ite_eq_right ns]
  have inrep : ∀ x : ZMod n, lo ≤ rep HX x ∧ rep HX x ≤ hi := fun x => by
    have := rep_bounds HX x
    omega
  have known : ∀ x, ¬(π x = 0 ∧ π x + (β : ZMod g) = 0) → Q x = P (π x) := by
    intro x ns
    have := valP (rep HX x) (inrep x).1 (inrep x).2 (by rwa [dvd2, rep_cast])
    rw [show ((rep HX x : ℤ) : ZMod g) = π x by rw [← πint, rep_cast]] at this
    exact this
  have eqn : ∀ i j l : ZMod n, i + j + l = (M₀ : ZMod n) - α - β → π j ≠ 0 → π l ≠ 0 →
      O i j + (F' i * (Q j + Q l) + F' j * (Q l + Q i) + F' l * (Q i + Q j)) = 0 := by
    intro i j l sum pj pl
    set i0 := rep HX i with hi0
    set j0 := rep (B + 1) j with hj0
    set l0 := M₀ - lam - i0 - j0 with hl0
    have bi := rep_bounds HX i
    have bj := rep_bounds (B + 1) j
    have ci : (i0 : ZMod n) = i := rep_cast _ _
    have cj : (j0 : ZMod n) = j := rep_cast _ _
    have cl : (l0 : ZMod n) = l := by
      rw [hl0, hlam]
      push_cast
      rw [ci, cj]
      linear_combination -sum
    have li : lo ≤ i0 ∧ i0 ≤ hi := by omega
    have lj : lo ≤ j0 ∧ j0 ≤ hi := by omega
    have ll : lo ≤ l0 ∧ l0 ≤ hi := by omega
    have nj : ¬(g : ℤ) ∣ j0 := by rw [dvd, cj]; exact pj
    have nl : ¬(g : ℤ) ∣ l0 := by rw [dvd, cl]; exact pl
    have H := histories_of_pairSum (α := α) (β := β) (i := i0) (j := j0) (l := l0) reflU reflV
      (by omega) (cyclic i0 j0 l0 li.1 li.2 lj.1 lj.2 ll.1 ll.2 (by omega))
    have zU : ∀ x : ℤ, ¬(g : ℤ) ∣ x → ∀ y, firstOld U V hU hV lam α x y = 0 := by
      intro x nx y
      refine sum_eq_zero fun u hu => ?_
      rw [mem_filter] at hu
      rw [show U u x = 0 from by_contra fun nz => nx (gridU u hu.2 x nz).1, zero_mul]
    have zV : ∀ x : ℤ, ¬(g : ℤ) ∣ x → ∀ y, secondOld U V hU hV lam α β x y = 0 := by
      intro x nx y
      refine sum_eq_zero fun v hv => ?_
      rw [mem_filter] at hv
      rw [show V v x = 0 from by_contra fun nz => nx (gridV v hv.2.1 x nz).1, zero_mul]
    have lamZ : (lam : ZMod n) = α + β := by rw [hlam, Int.cast_add]
    have other : ∀ (W : ℤ → ℤ → K) (Wc : ℤ → ZMod n → K),
        (∀ v i, W v i = -W v (M₀ - v - i)) →
        (∀ w x, π x ≠ 0 → Wc w x = -Wc w ((M₀ - w : ℤ) - x)) → ∀ u w : ℤ,
        W w l0 = Wc w l → W w j0 = Wc w j → w = lam - u →
        W w j0 - W w (i0 + j0 + u) = Wc w j - Wc w (j + (i + (u : ZMod n))) := by
      intro W Wc refl odd u w el ej ew
      have e1 : W w (i0 + j0 + u) = -Wc w l := by
        rw [refl, show M₀ - w - (i0 + j0 + u) = l0 by omega, el]
      have e2 : Wc w (j + (i + (u : ZMod n))) = -Wc w l := by
        rw [odd w l pl, neg_neg]
        congr 1
        rw [ew]
        push_cast
        rw [lamZ]
        linear_combination sum
      rw [e1, e2, ej]
    have old : firstOld U V hU hV lam α i0 j0 + secondOld U V hU hV lam α β i0 j0 = O i j := by
      simp only [hO]
      unfold firstOld secondOld
      rw [← hS, ← hT]
      congr 1
      · refine sum_congr rfl fun u hu => ?_
        rw [hS, mem_filter] at hu
        have w : β < lam - u := by omega
        have el := valV _ w l0 ll.1 ll.2 nl
        have ej := valV _ w j0 lj.1 lj.2 nj
        rw [cl] at el
        rw [cj] at ej
        rw [← hi0, other V Vc reflV oddV u _ el ej rfl]
      · refine sum_congr rfl fun v hv => ?_
        rw [hT, mem_filter] at hv
        have w : α < lam - v := by omega
        have el := valU _ w l0 ll.1 ll.2 nl
        have ej := valU _ w j0 lj.1 lj.2 nj
        rw [cl] at el
        rw [cj] at ej
        rw [← hi0, other U Uc reflU oddU v _ el ej rfl]
    have pos : ∀ (x : ZMod n) (x0 : ℤ), (x0 : ZMod n) = x → lo ≤ x0 → x0 ≤ hi → π x ≠ 0 →
        U α x0 = F' x ∧ V β x0 = Q x := by
      intro x x0 cx h1 h2 px
      have nx : ¬(g : ℤ) ∣ x0 := by rwa [dvd, cx]
      constructor
      · rw [F'off x fun c => px c.1, valF x0 h1 h2 fun c => nx c.1, cx]
      · rw [known x fun c => px c.1, valP x0 h1 h2 fun c => nx c.1,
          show (x0 : ZMod g) = π x by rw [← πint, cx]]
    obtain ⟨Uj, Vj⟩ := pos j j0 cj lj.1 lj.2 pj
    obtain ⟨Ul, Vl⟩ := pos l l0 cl ll.1 ll.2 pl
    have Vi : V β i0 = Q i := rfl
    have Ui : U α i0 = F' i := by
      by_cases ex : π i = 0 ∧ π i + (α : ZMod g) = 0
      · simp only [hF', ite_eq_left ex]
        rfl
      · rw [F'off i ex, valF i0 li.1 li.2 (by rwa [dvd2, ci]), ci]
    rw [midSum_diagonal U V ha hb, midSum_diagonal U V ha hb, midSum_diagonal U V ha hb,
      zU j0 nj, zU l0 nl, zV j0 nj, zV l0 nl, old, Ui, Uj, Ul, Vi, Vj, Vl] at H
    linear_combination H
  have bint : π (β : ZMod n) = (β : ZMod g) := πint β
  have aint : π (α : ZMod n) = (α : ZMod g) := πint α
  have oddF' : ∀ x, π x ≠ 0 → F' x = -F' ((M₀ : ZMod n) - (α : ZMod n) - x) := by
    intro x px
    rw [F'off x fun c => px c.1, F'off, oddF x px]
    rintro ⟨_, c⟩
    rw [map_sub, map_sub, (dvd M₀).1 hM, aint] at c
    exact px (by linear_combination -c)
  have res := unknown_completion h F' Q O (M := (M₀ : ZMod n)) (a := (α : ZMod n))
    (b := (β : ZMod n)) ((dvd M₀).1 hM) P mean oddF' (by rwa [← hπ, bint]) least
    (by rwa [← hπ, bint]) eqn
  rw [← hπ, aint, bint] at res
  obtain ⟨Fc, val, odd, all⟩ := res
  exact ⟨Fc, fun x ns => (F'off x ns).symm.trans (val x ns), odd, all⟩

end SkewExistenceAyb.ChangeWords
