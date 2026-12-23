import EdreiRecon.JacobiNoGo
import EdreiRecon.LowOrderObstruction
import EdreiRecon.Rectangles
import EdreiRecon.LagrangeCoefficients

/-!
# Axiom-footprint guards

Each headline result must depend on exactly `[propext, Classical.choice, Quot.sound]`.
These are regression tests rather than documentation: a `sorry` anywhere in a proof makes
`#print axioms` report `sorryAx`, `#guard_msgs` then errors, and `lake build` fails.
-/

namespace EdreiRecon

/-- info: 'EdreiRecon.jacobi_step_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobi_step_two

/-- info: 'EdreiRecon.jacobi_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobi_residual

/-- info: 'EdreiRecon.jacobi_residual_not_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobi_residual_not_multiple

/-- info: 'EdreiRecon.jacobi_no_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobi_no_go

/-- info: 'EdreiRecon.schur3_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms schur3_refl

/-- info: 'EdreiRecon.schur111_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms schur111_refl

/-- info: 'EdreiRecon.hausdorff_band_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hausdorff_band_refl

/-- info: 'EdreiRecon.bernoulli_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bernoulli_sign

/-- info: 'EdreiRecon.hausdorff_not_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hausdorff_not_sufficient

/-- info: 'EdreiRecon.R_three_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_three_two

/-- info: 'EdreiRecon.t_system_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms t_system_two

/-- info: 'EdreiRecon.zero_propagation_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_propagation_two

/-- info: 'EdreiRecon.first_boundary_levels_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_boundary_levels_interior

/-- info: 'EdreiRecon.obstruction_iff_rectangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms obstruction_iff_rectangles

/-- info: 'EdreiRecon.reflection_transposes_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reflection_transposes_rectangle

end EdreiRecon
