import Rainbow

#check Rainbow.torus_bounds
#check Rainbow.bounded_gap
#check Rainbow.exact_when_fits
#check Rainbow.exact_seven_series
#check Rainbow.exact_seven_eightyfour
#print axioms Rainbow.torus_bounds
#print axioms Rainbow.bounded_gap
#print axioms Rainbow.exact_when_fits
#print axioms Rainbow.exact_seven_series
#print axioms Rainbow.exact_seven_eightyfour

-- Make a local or CI audit fail on any additional transitive axiom.
run_cmd
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in [``Rainbow.torus_bounds, ``Rainbow.bounded_gap,
      ``Rainbow.exact_when_fits, ``Rainbow.exact_seven_series, ``Rainbow.exact_seven_eightyfour] do
    for dependency in (← Lean.collectAxioms theoremName) do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {theoremName}"
