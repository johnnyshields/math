/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsRunAssembly
import SkewRestorationBash.Exit.CellsTerminalKill
import SkewRestorationBash.Exit.CellsBadRunAssembly
import SkewRestorationBash.Exit.CellsTerminalNodes

/-!
# The closing steps of the terminal matrix energy

The head-run argument of `rs:terminal-matrix-energy` (paragraph M2) has three closing steps after the
formula for the last column of \(U=TD+\Omega\):

* **The input kernel completed by \(e_w\)** (`terminal_full_edge`).  An equation \(XU=0\) known on the
  vectors \(t_{d'}=e_{d'}-\rho_{d'}e_w\), \(d'<w\), is a full matrix equation as soon as \(X\) kills
  \(Ue_w\).  For a shift \(q\ge L\) the vector \(Ue_w\) is zero (`terminalEnter_last_col_zero`); for
  \(q<L\) the annihilation of the terminal block supplies it (`kill_Kd_last_col`).
* **The other end by reflection** (`terminal_exit_full`).  The exit equation \(VX_r=0\) is the frame
  turn of the entering equation of the turned node, which is again an equation on the kernel
  completed by \(e_w\).
* **The identity at \(v\) with the known full edges** (`terminal_run_strictly_lower`).  With both
  boundary edges full at every shift, the descending offset induction removes the greatest offset of
  every node, so every difference is strictly lower triangular.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Closing

variable {w : ℕ}

/-- The entering matrix \(U_d=(T_d-\rho_dT_w)D+\Omega\) of the shift \(d\), with
\(\Omega=M_{Dt_d}\); zero outside the range. -/
noncomputable def terminalEnter (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ρ : Fin (w + 1) → CohField) (d : ℕ) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  if hd : d < w + 1 then
    (ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
        D + connMat (D *ᵥ tdVec w d hd ρ)
  else 0

/-- The exit matrix \(V_d=D(T_d-\rho_dT_w)-\Omega\) of the shift \(d\); zero outside the range. -/
noncomputable def terminalExit (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ρ : Fin (w + 1) → CohField) (d : ℕ) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  if hd : d < w + 1 then
    D * (ordinaryStrideShift CohField (w + 1) d -
          ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) -
      connMat (D *ᵥ tdVec w d hd ρ)
  else 0

theorem terminalEnter_of_lt (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ρ : Fin (w + 1) → CohField) {d : ℕ} (hd : d < w + 1) :
    terminalEnter D ρ d =
      (ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
        D + connMat (D *ᵥ tdVec w d hd ρ) := by
  simp [terminalEnter, hd]

theorem terminalExit_of_lt (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ρ : Fin (w + 1) → CohField) {d : ℕ} (hd : d < w + 1) :
    terminalExit D ρ d =
      D * (ordinaryStrideShift CohField (w + 1) d -
          ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) -
        connMat (D *ᵥ tdVec w d hd ρ) := by
  simp [terminalExit, hd]

/-- **\(Ue_w\) vanishes at every shift \(q\ge L\).**  If the weighted reflection sends \(D\) to
\(-D\), \(D_{0w}=0\) and the last column of \(D\) is supported in \([w-L,w]\), the entering matrix
of every shift \(d\ge L\) kills \(e_w\). -/
theorem terminalEnter_last_col_zero (g h : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.coeff 0 (g : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.coeff 0 (h : PowerSeries CohField) = 1)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (L : ℕ) (hLw : L ≤ w)
    (h0w : D 0 (Fin.last w) = 0)
    (hsupp : ∀ a : Fin (w + 1), a.val + L < w → D a (Fin.last w) = 0)
    (hΨ : ordinaryCapFrameTurn g h D = -D)
    (ρ : Fin (w + 1) → CohField) {d : ℕ} (hd : d < w + 1) (hLd : L ≤ d) :
    terminalEnter D ρ d *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) = 0 := by
  rw [terminalEnter_of_lt D ρ hd]
  ext i
  rw [Matrix.mulVec_single_one]
  have := terminal_U_last_col_zero_of_reflection g h hg0 hh0 D L hLw h0w hsupp hΨ ρ ⟨d, hd⟩ hLd i
  simpa [tdVec, connMat, terminalMult] using this

/-- **The input kernel completed by \(e_w\).**  An equation \(XU=0\) on every \(t_{d'}\),
\(d'<w\), is the full matrix equation once \(X\) kills \(Ue_w\). -/
theorem terminal_full_edge (X U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ρ : Fin (w + 1) → CohField)
    (hker : ∀ d' (hd' : d' < w + 1), d' < w → X *ᵥ (U *ᵥ tdVec w d' hd' ρ) = 0)
    (hlast : X *ᵥ (U *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) = 0) :
    X * U = 0 :=
  matrix_zero_of_td (X * U) ρ (fun d' hd' hlt => by rw [← Matrix.mulVec_mulVec]; exact hker d' hd' hlt)
    (by rw [← Matrix.mulVec_mulVec]; exact hlast)

/-- **The entering equation at the shift \(d\), from its kernel form.**  For \(d\ge L\) no
hypothesis on \(X\) is needed beyond the kernel; for \(d<L\), \(X\) kills the terminal interval. -/
theorem terminal_enter_full (g h : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.coeff 0 (g : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.coeff 0 (h : PowerSeries CohField) = 1)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (L : ℕ) (hLw : L ≤ w)
    (h0w : D 0 (Fin.last w) = 0)
    (hsupp : ∀ a : Fin (w + 1), a.val + L < w → D a (Fin.last w) = 0)
    (hΨ : ordinaryCapFrameTurn g h D = -D)
    (ρ : Fin (w + 1) → CohField) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hk : 0 < L → TerminalKill L X) {d : ℕ} (hd : d < w + 1)
    (hker : ∀ d' (hd' : d' < w + 1), d' < w →
      X *ᵥ (terminalEnter D ρ d *ᵥ tdVec w d' hd' ρ) = 0) :
    X * terminalEnter D ρ d = 0 := by
  refine terminal_full_edge X _ ρ hker ?_
  by_cases hLd : L ≤ d
  · rw [terminalEnter_last_col_zero g h hg0 hh0 D L hLw h0w hsupp hΨ ρ hd hLd, Matrix.mulVec_zero]
  · have hL : 0 < L := by omega
    have := kill_Kd_last_col X D (hk hL) h0w hsupp ρ d hd
    rw [terminalEnter_of_lt D ρ hd]
    exact this

/-- The reflection step: the full entering equation of the frame turn of \(X\) gives the full exit
equation of \(X\). -/
theorem terminal_exit_of_turn_full (g h : (PowerSeries CohField)ˣ)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (ρ : Fin (w + 1) → CohField)
    (X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) {d : ℕ} (hd : d < w + 1)
    (hΨ : ordinaryCapFrameTurn g h D = -D)
    (hfull : ordinaryCapFrameTurn g h X * terminalEnter D ρ d = 0) :
    terminalExit D ρ d * X = 0 := by
  rw [terminalEnter_of_lt D ρ hd] at hfull
  rw [terminalExit_of_lt D ρ hd]
  refine exit_of_reflected_entering g h D (-D) X (ordinaryCapFrameTurn g h X) _
    (tdVec w d hd ρ) hΨ rfl (frame_turn_strideDiff g h d (ρ ⟨d, hd⟩)) rfl ?_
  have e : (ordinaryStrideShift CohField (w + 1) d -
        ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) * -D +
      connMat (-D *ᵥ tdVec w d hd ρ) =
      -((ordinaryStrideShift CohField (w + 1) d -
        ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) * D +
      connMat (D *ᵥ tdVec w d hd ρ)) := by
    have e1 : connMat (-D *ᵥ tdVec w d hd ρ) = -connMat (D *ᵥ tdVec w d hd ρ) := by
      rw [Matrix.neg_mulVec]; exact (connMatLin w).map_neg _
    rw [e1, Matrix.mul_neg]
    abel
  rw [e, Matrix.mul_neg, hfull, neg_zero]

/-- **The other end by reflection.**  The exit equation \(V_dX=0\) follows from the entering
equation of the frame turn of \(X\), which is again an equation on the kernel completed by
\(e_w\). -/
theorem terminal_exit_full (g h : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.coeff 0 (g : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.coeff 0 (h : PowerSeries CohField) = 1)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (L : ℕ) (hLw : L ≤ w)
    (h0w : D 0 (Fin.last w) = 0)
    (hsupp : ∀ a : Fin (w + 1), a.val + L < w → D a (Fin.last w) = 0)
    (hΨ : ordinaryCapFrameTurn g h D = -D)
    (ρ : Fin (w + 1) → CohField) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hk : 0 < L → TerminalKill L (ordinaryCapFrameTurn g h X)) {d : ℕ} (hd : d < w + 1)
    (hker : ∀ d' (hd' : d' < w + 1), d' < w →
      ordinaryCapFrameTurn g h X *ᵥ (terminalEnter D ρ d *ᵥ tdVec w d' hd' ρ) = 0) :
    terminalExit D ρ d * X = 0 :=
  terminal_exit_of_turn_full g h D ρ X hd hΨ
    (terminal_enter_full g h hg0 hh0 D L hLw h0w hsupp hΨ ρ (ordinaryCapFrameTurn g h X)
      hk hd hker)

/-- The entering equation at a shift \(d\ge L\), from its kernel form alone. -/
theorem terminal_enter_full_of_le (g h : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.coeff 0 (g : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.coeff 0 (h : PowerSeries CohField) = 1)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (L : ℕ) (hLw : L ≤ w)
    (h0w : D 0 (Fin.last w) = 0)
    (hsupp : ∀ a : Fin (w + 1), a.val + L < w → D a (Fin.last w) = 0)
    (hΨ : ordinaryCapFrameTurn g h D = -D)
    (ρ : Fin (w + 1) → CohField) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    {d : ℕ} (hd : d < w + 1) (hLd : L ≤ d)
    (hker : ∀ d' (hd' : d' < w + 1), d' < w →
      X *ᵥ (terminalEnter D ρ d *ᵥ tdVec w d' hd' ρ) = 0) :
    X * terminalEnter D ρ d = 0 := by
  refine terminal_full_edge X _ ρ hker ?_
  rw [terminalEnter_last_col_zero g h hg0 hh0 D L hLw h0w hsupp hΨ ρ hd hLd, Matrix.mulVec_zero]

/-- The exit equation at a shift \(d\ge L\), from its kernel form alone. -/
theorem terminal_exit_full_of_le (g h : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.coeff 0 (g : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.coeff 0 (h : PowerSeries CohField) = 1)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (L : ℕ) (hLw : L ≤ w)
    (h0w : D 0 (Fin.last w) = 0)
    (hsupp : ∀ a : Fin (w + 1), a.val + L < w → D a (Fin.last w) = 0)
    (hΨ : ordinaryCapFrameTurn g h D = -D)
    (ρ : Fin (w + 1) → CohField) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    {d : ℕ} (hd : d < w + 1) (hLd : L ≤ d)
    (hker : ∀ d' (hd' : d' < w + 1), d' < w →
      ordinaryCapFrameTurn g h X *ᵥ (terminalEnter D ρ d *ᵥ tdVec w d' hd' ρ) = 0) :
    terminalExit D ρ d * X = 0 := by
  have hfull := terminal_enter_full_of_le g h hg0 hh0 D L hLw h0w hsupp hΨ ρ
    (ordinaryCapFrameTurn g h X) hd hLd hker
  exact terminal_exit_of_turn_full g h D ρ X hd hΨ hfull

/-- **The identity at every shift with the known full edges.**  Zero exterior values, the
entering and exit equations on the kernel completed by \(e_w\) (the latter on the frame turn of the
last node), the interior and same-index equations at each shift, and zero corners give no entry on
or above the diagonal of any node.  The terminal block is annihilated by the first node and by the
turn of the last node when \(L>0\); for the shifts \(d\ge L\) no annihilation is used. -/
theorem terminal_run_strictly_lower (g h : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.coeff 0 (g : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.coeff 0 (h : PowerSeries CohField) = 1)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (L : ℕ) (hLw : L ≤ w)
    (h0w : D 0 (Fin.last w) = 0)
    (hsupp : ∀ a : Fin (w + 1), a.val + L < w → D a (Fin.last w) = 0)
    (hΨ : ordinaryCapFrameTurn g h D = -D)
    (ρ : Fin (w + 1) → CohField)
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (r : ℕ)
    (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hk1 : 0 < L → TerminalKill L (X 1))
    (hkr : 0 < L → TerminalKill L (ordinaryCapFrameTurn g h (X r)))
    (hent : ∀ d, d < w →
      (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) → 1 ≤ r →
      ∀ d' (hd' : d' < w + 1), d' < w →
        X 1 *ᵥ (terminalEnter D ρ d *ᵥ tdVec w d' hd' ρ) = 0)
    (hexit : ∀ d, d < w →
      (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) → 1 ≤ r →
      ∀ d' (hd' : d' < w + 1), d' < w →
        ordinaryCapFrameTurn g h (X r) *ᵥ (terminalEnter D ρ d *ᵥ tdVec w d' hd' ρ) = 0)
    (hint : ∀ d < w, ∀ j, 1 ≤ j → j < r → pairedRiccati (terminalEnter D ρ d)
      (terminalExit D ρ d)
      (ordinaryStrideShift CohField (w + 1) d - runRho ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X j) = 0)
    (hsame : ∀ d < w, ∀ j ≤ r, pairedRiccati (terminalEnter D ρ d) (terminalExit D ρ d)
      (ordinaryStrideShift CohField (w + 1) d - runRho ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X (j + 1)) = 0)
    (hcorner : ∀ j ≤ r + 1, X j 0 (Fin.last w) = 0) :
    ∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a ≤ b → X j a b = 0 := by
  refine run_upper_zero_of_ingredients X r (runRho ρ) (terminalEnter D ρ) (terminalExit D ρ)
    h0 hr (fun d hd hc hr1 => ?_) (fun d hd hc hr1 => ?_) hint hsame hcorner
  · exact terminal_enter_full g h hg0 hh0 D L hLw h0w hsupp hΨ ρ (X 1) hk1 (by omega)
      (hent d hd hc hr1)
  · exact terminal_exit_full g h hg0 hh0 D L hLw h0w hsupp hΨ ρ (X r) hkr (by omega)
      (hexit d hd hc hr1)

end Closing

section Kill

variable {w : ℕ}

open Classical in
/-- **The annihilation of the terminal block, from the equations on the kernel completed by
\(e_w\).**  The entering and exit equations of `terminal_kill_of_run_equations` are required only
on the vectors \(t_{d'}\) (the exit one on the frame turn of the last node), at the shifts
\(d\ge L\), where \(Ue_w=0\) completes the kernel.  Every node of the run then kills each input
supported on the terminal interval \([w-L,w]\). -/
theorem terminal_kill_of_run_kernel_equations {F H : Diagram} {n p w L s r : ℕ}
    (gr : ℕ → ℕ) (ρ0 : Fin (w + 1) → CohField)
    (hs : s + L = w) (hL : 0 < L) (hLw : L < w) (hs1 : 1 ≤ s) (hp : 0 < p)
    (hH : IsConnectedSkew H) (hF : IsConnectedSkew F)
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hgauge : ∀ k ≤ L, wholeCreationCoefficients (cellProfile H).2 hHT k =
      wholeCreationCoefficients (cellProfile F).2 hFT k)
    (hgH : wholeCreationCoefficients (cellProfile H).2 hHT 0 = 1)
    (N : H8NativeRead w)
    (hlastrow : Fin.last w ∈ N.zero.rows)
    (hz : ∀ b : Fin (w + 1), b.val < s → N.zero.physicalInverse b (Fin.last w) = 0)
    (hne : N.zero.physicalInverse ⟨s, by omega⟩ (Fin.last w) ≠ 0)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (O : H8NativeRead w)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hturn : ordinaryCapTurn O.zero.physicalInverse = N.zero.physicalInverse)
    (hsuppD : ∀ a : Fin (w + 1), a.val + L < w → (N.zeroModel - O.zeroModel) a (Fin.last w) = 0)
    (gH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hX : ∀ j, 1 ≤ j → j ≤ r →
      X j = headWin hHT p w (gr j) - headWin hFT p w (gr j))
    (hent : ∀ d, L ≤ d → d < w →
      (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      1 ≤ r → ∀ d' (hd' : d' < w + 1), d' < w →
        X 1 *ᵥ (terminalEnter (N.zeroModel - O.zeroModel) ρ0 d *ᵥ tdVec w d' hd' ρ0) = 0)
    (hexit : ∀ d, L ≤ d → d < w →
      (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      1 ≤ r → ∀ d' (hd' : d' < w + 1), d' < w →
        ordinaryCapFrameTurn O.gauge N.gauge (X r) *ᵥ
          (terminalEnter (N.zeroModel - O.zeroModel) ρ0 d *ᵥ tdVec w d' hd' ρ0) = 0)
    (hint : ∀ d, L ≤ d → d < w → ∀ j, 1 ≤ j → j < r →
      pairedRiccati (terminalEnter (N.zeroModel - O.zeroModel) ρ0 d)
      (terminalExit (N.zeroModel - O.zeroModel) ρ0 d)
      (ordinaryStrideShift CohField (w + 1) d - runRho ρ0 d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X j) = 0)
    (hsame : ∀ d, L ≤ d → d < w → ∀ j ≤ r,
      pairedRiccati (terminalEnter (N.zeroModel - O.zeroModel) ρ0 d)
      (terminalExit (N.zeroModel - O.zeroModel) ρ0 d)
      (ordinaryStrideShift CohField (w + 1) d - runRho ρ0 d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X (j + 1)) = 0)
    (hcorner : ∀ j ≤ r + 1, X j 0 (Fin.last w) = 0)
    (hfit : ∀ j, 1 ≤ j → j ≤ r → gr j * p + 0 + (w + 1) ≤ n + 1)
    (hg1 : ∀ j, 1 ≤ j → j ≤ r → 1 ≤ gr j)
    (hfH : ∀ j, 1 ≤ j → j ≤ r → FreeAt H p w (gr j))
    (hfF : ∀ j, 1 ≤ j → j ≤ r → FreeAt F p w (gr j))
    (hFnode : ∀ j, 1 ≤ j → j ≤ r → headWin hFT p w (gr j) = N.zeroModel)
    (hrows : ∀ j, 1 ≤ j → j ≤ r → ∀ i : Fin (w + 1),
      (i ∈ N.zero.rows ↔ Xw F ((gr j * p + 0 + i.val : ℕ) : ℤ) = 1) ∧
      (i ∈ N.zero.cols ↔ Yw F ((gr j * p + 0 + i.val : ℕ) : ℤ) = 1)) :
    ∀ j, 1 ≤ j → j ≤ r → TerminalKill L (X j)  := by
  obtain ⟨h0w, -, hΨ⟩ := D0_facts_of_turn N O hg0 hh0 hturn
  have hg0' : PowerSeries.coeff 0 (O.gauge : PowerSeries CohField) = 1 := by
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hh0' : PowerSeries.coeff 0 (N.gauge : PowerSeries CohField) = 1 := by
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact terminal_kill_of_run_equations (F := F) (H := H) (n := n) (p := p) (w := w) (L := L)
    (s := s) (r := r) gr (runRho ρ0) (terminalEnter (N.zeroModel - O.zeroModel) ρ0)
    (terminalExit (N.zeroModel - O.zeroModel) ρ0) hs hL hLw hs1 hp hH hF hHT hFT hgauge hgH N
    hlastrow hz hne hg0 gH gF X h0 hr hX
    (fun d hLd hdw hceil hr1 => terminal_enter_full_of_le O.gauge N.gauge hg0' hh0'
      (N.zeroModel - O.zeroModel) L hLw.le h0w hsuppD hΨ ρ0 (X 1) (by omega) hLd
      (hent d hLd hdw hceil hr1))
    (fun d hLd hdw hceil hr1 => terminal_exit_full_of_le O.gauge N.gauge hg0' hh0'
      (N.zeroModel - O.zeroModel) L hLw.le h0w hsuppD hΨ ρ0 (X r) (by omega) hLd
      (hexit d hLd hdw hceil hr1))
    hint hsame hcorner hfit hg1 hfH hfF hFnode hrows

end Kill

section Witness

variable {w : ℕ}

/-- The matrix with a single entry one below the diagonal, of size two. -/
noncomputable def witSubdiagonal : Matrix (Fin 2) (Fin 2) CohField := Matrix.of ![![0, 0], ![1, 0]]

theorem witSubdiagonal_shift_one : ordinaryStrideShift CohField 2 1 = witSubdiagonal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ordinaryStrideShift, witSubdiagonal]

theorem witSubdiagonal_shift_zero : ordinaryStrideShift CohField 2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ordinaryStrideShift]

theorem witSubdiagonal_sq : witSubdiagonal * witSubdiagonal = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witSubdiagonal, Matrix.mul_apply, Fin.sum_univ_two]

theorem terminalEnter_zero (ρ : Fin (w + 1) → CohField) (d : ℕ) : terminalEnter 0 ρ d = 0 := by
  by_cases hd : d < w + 1
  · rw [terminalEnter_of_lt 0 ρ hd]; simp [connMat_zero]
  · simp [terminalEnter, hd]

theorem terminalExit_zero (ρ : Fin (w + 1) → CohField) (d : ℕ) : terminalExit 0 ρ d = 0 := by
  by_cases hd : d < w + 1
  · rw [terminalExit_of_lt 0 ρ hd]; simp [connMat_zero]
  · simp [terminalExit, hd]

/-- **Non-vacuity of `terminal_run_strictly_lower`.**  With \(w=1\), \(L=0\), trivial gauges, the
native difference \(D=0\) and the run \(X_1=e_1e_0^{\mathsf t}\), \(X_0=X_2=0\) (nonzero and
strictly lower triangular), every hypothesis holds; the conclusion is the theorem's. -/
theorem terminal_run_strictly_lower_witness :
    (∀ j ≤ 1 + 1, ∀ a b : Fin (1 + 1), a ≤ b →
      (fun j : ℕ => if j = 1 then witSubdiagonal else 0) j a b = 0) ∧
    (fun j : ℕ => if j = 1 then witSubdiagonal else 0) 1 1 0 ≠ 0 := by
  have hz : ordinaryCapFrameTurn (1 : (PowerSeries CohField)ˣ) 1
      (0 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) CohField) = 0 := by
    have := frame_turn_smul (1 : (PowerSeries CohField)ˣ) 1 (0 : CohField)
      (0 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) CohField)
    simpa using this
  refine ⟨?_, ?_⟩
  · refine terminal_run_strictly_lower (w := 1) 1 1 (by simp) (by simp) 0 0 (Nat.zero_le _)
      (by simp) (fun a ha => by simp) (by rw [hz, neg_zero]) (fun _ => 0)
      (fun j : ℕ => if j = 1 then witSubdiagonal else 0) 1 (by simp) (by simp)
      (fun h => absurd h (lt_irrefl 0)) (fun h => absurd h (lt_irrefl 0)) ?_ ?_ ?_ ?_ ?_
    · intro d hd hc hr1 d' hd' hd'w
      rw [terminalEnter_zero, Matrix.zero_mulVec, Matrix.mulVec_zero]
    · intro d hd hc hr1 d' hd' hd'w
      rw [terminalEnter_zero, Matrix.zero_mulVec, Matrix.mulVec_zero]
    · intro d hd j h1 h2; omega
    · intro d hd j hj
      have hd0 : d = 0 := by omega
      subst hd0
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · have hr : runRho (fun _ : Fin (1 + 1) => (0 : CohField)) 0 = 0 := by simp [runRho]
        simp [pairedRiccati, terminalEnter_zero, terminalExit_zero, hr, witSubdiagonal_shift_zero,
          witSubdiagonal_sq]
      · simp [pairedRiccati, terminalEnter_zero, terminalExit_zero]
    · intro j hj
      by_cases h1 : j = 1
      · subst h1; simp [witSubdiagonal]
      · simp [h1]
  · simp [witSubdiagonal]

end Witness

end SkewRestorationBash
