module

public import Solution

/-!
# Formal audit of `Solution` (`arXiv:2612.30858`)

Checks that every advertised theorem in `Solution.lean` depends strictly on Lean's three standard
axioms `[propext, Classical.choice, Quot.sound]`.
-/

/--
info: 'OverpartitionParityBias.thm_main1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OverpartitionParityBias.thm_main1

/--
info: 'OverpartitionParityBias.thm_main2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OverpartitionParityBias.thm_main2

/--
info: 'OverpartitionParityBias.thm_main3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OverpartitionParityBias.thm_main3

/--
info: 'OverpartitionParityBias.thm_c1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OverpartitionParityBias.thm_c1

/--
info: 'OverpartitionParityBias.thm_c2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OverpartitionParityBias.thm_c2

/--
info: 'OverpartitionParityBias.thm_c3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OverpartitionParityBias.thm_c3

/--
info: 'OverpartitionParityBias.thm_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OverpartitionParityBias.thm_square

/--
info: 'OverpartitionParityBias.thm_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OverpartitionParityBias.thm_orbits
