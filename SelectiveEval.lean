module

public import SelectiveEval.Statement
public import SelectiveEval.ClampedDescent
public import SelectiveEval.FiniteConcentration
public import SelectiveEval.IPPPhaseTransition
public import SelectiveEval.RobustBoundaries
public import SelectiveEval.KBinFarkasLP
public import SelectiveEval.PassiveAmenability
public import SelectiveEval.F2FourierCore
public import SelectiveEval.SelfCorrectionPhase
public import SelectiveEval.Witnesses
public import SelectiveEval.Master

/-!
# SelectiveEval

Thin zero-declaration root barrel importing all 11 acyclic Lean 4.36.0 modules for
*Certifiable Black-Box Selective Evaluation: Closing the Evaluator-Mismatch Interactive Gap,
Robust Feasibility Polytopes, and Even–Odd Self-Correction Phase Transitions*.
All proof-free definitions and top-level `: Prop` specifications live in
`SelectiveEval/Statement.lean`, and all top-level proofs are assembled in
`SelectiveEval/Master.lean` (`selectiveEvalMaster`).
-/
