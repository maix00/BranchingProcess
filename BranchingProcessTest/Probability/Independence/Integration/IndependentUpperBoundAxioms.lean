module

public import Probability.Independence.Integration.IndependentUpperBound

@[expose] public section

/- Axiom audit for the independent-upper-bound endpoint expectation bound. -/
#print axioms
  ProbabilityTheory.integral_le_of_eventwise_upper_bound_of_independent_upper_bound

#print axioms
  ProbabilityTheory.integral_le_of_eventwise_upper_bound_of_independent_upper_bound_abs
