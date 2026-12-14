module

public import Lean
public import SelectiveEval

/-!
Fail-closed `.olean` isolation, dual-tier axiom/computability, extended compiler-override
and meta/IO/partial source guard, and specification-lock audit for `SelectiveEval`
(Lean 4.36.0 + Mathlib4 v4.36.0).

0. **Tier 0 — `SelectiveEval.Statement` `.olean` isolation check:**
   imports `SelectiveEval.Statement` independently via `Lean.importModules`
   (`trustLevel := 0, loadExts := false`) and asserts:
   (a) every direct import begins with `Init`, `Std`, or `Mathlib`, and the transitive
       `header.moduleNames` contains zero other `SelectiveEval.*` modules;
   (b) zero non-internal user `ConstantInfo.thmInfo` and zero `ConstantInfo.axiomInfo`
       among `SelectiveEval.Statement`'s own `modData.constNames` (filtering Lean 4
       compiler-auxiliary lemmas via `isCompilerAuxName`).
1. **Compile-time specification locks (`StatementLocks`):** confirm definitional equality
   between the proved master & headline specification theorems in `SelectiveEval/Master.lean`
   and every top-level `: Prop` specification in `SelectiveEval/Statement.lean`.
2. **Tier 1a — Computable real, Finset, and specification definitions (`!isNoncomputable && !isUnsafe`,
   standard `{propext, Classical.choice, Quot.sound}`):** covers exported computable definitions
   whose Mathlib `ℝ`, `Finset`, or specification proof terms touch `Classical.choice`.
3. **Tier 1b — Choice-free discrete computable definitions (`!isNoncomputable && !isUnsafe`,
   strictly `{propext, Quot.sound}` — zero `Classical.choice`):** covers pure discrete
   interval-tree, transcript, two-bin assignment, and `F_2^d` vector/subspace definitions.
4. **Tier 2 — Principal theorems (`!isUnsafe`, `{propext, Classical.choice, Quot.sound}`):**
   headline and principal theorems spanning all 10 proof modules.
5. **Tier 3 — Fail-closed compiler-override, `unsafe`, and extended meta/IO/partial source guard:**
   scans `SelectiveEval.lean`, all 11 `.lean` files in `SelectiveEval/`, and
   `scripts/specification_checks.lean` (13 files total) after stripping nested block/line
   comments, string literals, raw strings, and char literals (keeping `«...»` guillemets
   atomic), failing closed if any `unsafe`, `implemented_by`, `csimp`, attribute
   `implemented_by`/`extern`/`csimp`, or extended forbidden token (`partial`, `initialize`,
   `builtin_initialize`, `run_cmd`, `IO.`, `Lean.Elab`, `opaque`, `macro`, `macro_rules`,
   `syntax`) appears.
-/

section StatementLocks

example : SelectiveEval.MainTheorem1Spec :=
  SelectiveEval.mainTheorem1Spec

example : SelectiveEval.MainTheorem2Spec :=
  SelectiveEval.mainTheorem2Spec

example : SelectiveEval.MainTheorem3Spec :=
  SelectiveEval.mainTheorem3Spec

example : SelectiveEval.MainTheorem4Spec :=
  SelectiveEval.mainTheorem4Spec

example :
    SelectiveEval.MainTheorem1Spec ∧ SelectiveEval.MainTheorem2Spec ∧
      SelectiveEval.MainTheorem3Spec ∧ SelectiveEval.MainTheorem4Spec :=
  SelectiveEval.selectiveEvalMaster

end StatementLocks

namespace AuditHelpers

meta section

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Compiler-auxiliary name classifier (recursive component & `.isInternalDetail` check). -/
def hasInternalComponent : Lean.Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | n@(.str p _) => n.isInternalDetail || hasInternalComponent p

def isCompilerAuxName (declName : Lean.Name) : Bool :=
  if Lean.isPrivateName declName then
    match Lean.privateToUserName? declName with
    | some u => hasInternalComponent u
    | none => true
  else
    hasInternalComponent declName

def isAllowedStmtImport (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "Init" || s.startsWith "Init." ||
  s == "Std" || s.startsWith "Std." ||
  s == "Mathlib" || s.startsWith "Mathlib."

def isOwnPkgModule (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "SelectiveEval" || s.startsWith "SelectiveEval."

/-- Strip Lean line comments (`--`), nested block comments (`/- ... -/`), raw strings
    (`r#*"..."#*`), string literals (`"..."`), and char literals, keeping guillemet
    identifiers (`«...»`) atomic and preserving token boundaries with spaces. -/
def stripLeanCommentsAndStrings (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  let mut inLine : Bool := false
  while i < n do
    let c := cs[i]!
    let next? : Option Char := if i + 1 < n then some cs[i + 1]! else none
    if inLine then
      if c == '\n' then
        inLine := false
        out := out.push '\n'
      else
        out := out.push ' '
      i := i + 1
    else if blockDepth > 0 then
      if c == '/' && next? == some '-' then
        blockDepth := blockDepth + 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else if c == '-' && next? == some '/' then
        blockDepth := blockDepth - 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else
        out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
    else if c == '-' && next? == some '-' then
      inLine := true
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '/' && next? == some '-' then
      blockDepth := 1
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '«' then
      out := out.push c
      i := i + 1
      while i < n && cs[i]! != '»' do
        out := out.push cs[i]!
        i := i + 1
      if i < n then
        out := out.push '»'
        i := i + 1
    else if c == 'r' && (i == 0 || !isIdentChar cs[i - 1]!) then
      let mut j := i + 1
      while j < n && cs[j]! == '#' do
        j := j + 1
      if j < n && cs[j]! == '"' then
        let hashes := j - (i + 1)
        let mut k := j + 1
        let mut done := false
        while k < n && !done do
          if cs[k]! == '"' && k + hashes < n then
            let mut ok := true
            for h in [1:hashes + 1] do
              if cs[k + h]! != '#' then ok := false
            if ok then
              k := k + hashes + 1
              done := true
            else
              k := k + 1
          else
            k := k + 1
        for p in [i:k] do
          out := out.push (if cs[p]! == '\n' then '\n' else ' ')
        i := k
      else
        out := out.push c
        i := i + 1
    else if c == '"' then
      out := out.push ' '
      i := i + 1
      let mut closed := false
      while i < n && !closed do
        let ch := cs[i]!
        if ch == '\\' && i + 1 < n then
          out := out.push ' '; out := out.push ' '
          i := i + 2
        else if ch == '"' then
          out := out.push ' '
          i := i + 1
          closed := true
        else
          out := out.push (if ch == '\n' then '\n' else ' ')
          i := i + 1
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 3 < n && cs[i + 1]! == '\\' && cs[i + 3]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 4
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 2 < n && cs[i + 1]! != '\'' && cs[i + 2]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 3
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

def extractIdentTokens (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut toks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    if cs[i]! == '«' then
      let mut j := i + 1
      let mut buf : Array Char := #[]
      while j < n && cs[j]! != '»' do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := if j < n then j + 1 else j
    else if isIdentChar cs[i]! then
      let mut j := i
      let mut buf : Array Char := #[]
      while j < n && isIdentChar cs[j]! do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := j
    else
      i := i + 1
  return toks

def containsDottedPrefix (s : String) (lhs : String) (rhs? : Option String := none) : Bool := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut i : Nat := 0
  while i < n do
    if isIdentChar cs[i]! then
      let mut j := i
      let mut buf : Array Char := #[]
      while j < n && isIdentChar cs[j]! do
        buf := buf.push cs[j]!
        j := j + 1
      let tok := String.ofList buf.toList
      if tok == lhs && j < n && cs[j]! == '.' then
        match rhs? with
        | none => return true
        | some want =>
          let mut k := j + 1
          let mut buf2 : Array Char := #[]
          while k < n && isIdentChar cs[k]! do
            buf2 := buf2.push cs[k]!
            k := k + 1
          if String.ofList buf2.toList == want then
            return true
      i := j
    else
      i := i + 1
  return false

def extractAttrBlocks (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let kw := "attribute".toList.toArray
  let mut blocks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    let isAtBracket := cs[i]! == '@' && i + 1 < n && cs[i + 1]! == '['
    let prevNonIdent := i == 0 || !isIdentChar cs[i - 1]!
    let mut isAttrKw := false
    if prevNonIdent && i + kw.size < n then
      isAttrKw := true
      for k in [0:kw.size] do
        if cs[i + k]! != kw[k]! then
          isAttrKw := false
      if isAttrKw && isIdentChar cs[i + kw.size]! then
        isAttrKw := false
    if isAtBracket then
      let mut j := i + 2
      let mut depth : Nat := 1
      let mut buf : Array Char := #[]
      while j < n && depth > 0 do
        let ch := cs[j]!
        if ch == '[' then depth := depth + 1
        else if ch == ']' then depth := depth - 1
        if depth > 0 then buf := buf.push ch
        j := j + 1
      blocks := blocks.push (String.ofList buf.toList)
      i := j
    else if isAttrKw then
      let mut j := i + kw.size
      while j < n && cs[j]!.isWhitespace do
        j := j + 1
      if j < n && cs[j]! == '[' then
        j := j + 1
        let mut depth : Nat := 1
        let mut buf : Array Char := #[]
        while j < n && depth > 0 do
          let ch := cs[j]!
          if ch == '[' then depth := depth + 1
          else if ch == ']' then depth := depth - 1
          if depth > 0 then buf := buf.push ch
          j := j + 1
        blocks := blocks.push (String.ofList buf.toList)
        i := j
      else
        i := i + kw.size
    else
      i := i + 1
  return blocks

def resolveByUserName (env : Lean.Environment) (target : Lean.Name) :
    Except String (Lean.Name × Lean.ConstantInfo) :=
  match env.find? target with
  | some info => .ok (target, info)
  | none =>
    let hits := env.constants.fold (init := #[]) fun acc nm info =>
      if Lean.privateToUserName? nm == some target then acc.push (nm, info) else acc
    if hits.size == 1 then .ok hits[0]!
    else if hits.isEmpty then .error s!"missing declaration: {target}"
    else .error s!"ambiguous private declaration {target}: {hits.map (·.1)}"

end

end AuditHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut violations : Array String := #[]

  -- Tier 0: Statement.lean .olean isolation check (trustLevel := 0, loadExts := false)
  IO.println "=== Tier 0: SelectiveEval.Statement .olean Isolation Check ==="
  let stmtMod : Name := `SelectiveEval.Statement
  Lean.initSearchPath (← Lean.findSysroot)
  let stmtEnv ← Lean.importModules #[{ module := stmtMod }] {} (trustLevel := 0) (loadExts := false)
  let mut stmtDirectCount : Nat := 0
  let mut stmtTransCount : Nat := 0
  let mut stmtUserThmCount : Nat := 0
  let mut stmtIntThmCount : Nat := 0
  let mut stmtNonIntCount : Nat := 0
  let mut stmtTotalCount : Nat := 0
  match stmtEnv.getModuleIdx? stmtMod with
  | none => violations := violations.push s!"[Tier 0] module {stmtMod} missing after importModules"
  | some mIdx =>
    let modData := stmtEnv.header.moduleData[mIdx.toNat]!
    stmtDirectCount := modData.imports.size
    for imp in modData.imports do
      if !AuditHelpers.isAllowedStmtImport imp.module then
        violations := violations.push s!"[Tier 0] disallowed direct import in {stmtMod}: {imp.module}"
    for m in stmtEnv.header.moduleNames do
      if m != stmtMod then
        stmtTransCount := stmtTransCount + 1
        if AuditHelpers.isOwnPkgModule m then
          violations := violations.push s!"[Tier 0] transitive own-package import in {stmtMod}: {m}"
    let privStmtEnv := stmtEnv.setExporting false
    for cName in modData.constNames do
      let some cInfo := privStmtEnv.find? cName | continue
      stmtTotalCount := stmtTotalCount + 1
      let isAux := AuditHelpers.isCompilerAuxName cName
      if !isAux then stmtNonIntCount := stmtNonIntCount + 1
      match cInfo with
      | .thmInfo _ =>
        if isAux then stmtIntThmCount := stmtIntThmCount + 1
        else
          stmtUserThmCount := stmtUserThmCount + 1
          violations := violations.push s!"[Tier 0] non-internal theorem in {stmtMod}: {cName}"
      | .axiomInfo _ =>
        violations := violations.push s!"[Tier 0] custom axiom in {stmtMod}: {cName}"
      | _ => pure ()
    if stmtUserThmCount == 0 then
      IO.println s!"  [OK-T0] {stmtMod}: directImports={stmtDirectCount} (all Init/Std/Mathlib), transitiveOtherMods={stmtTransCount} (0 own-pkg), userThms=0, internalAuxThms={stmtIntThmCount}, nonIntDecls={stmtNonIntCount}, totalDecls={stmtTotalCount}"

  -- Tier 1a: Computable real, Finset, and specification defs (standard 3 axioms, !isNoncomputable && !isUnsafe)
  let allowedStd : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let tier1aTargets : List Name := [
    `SelectiveEval.FinitePMF.Valid,
    `SelectiveEval.IsUnitValued,
    `SelectiveEval.IsBinaryValued,
    `SelectiveEval.posPart,
    `SelectiveEval.uMinus,
    `SelectiveEval.uPlus,
    `SelectiveEval.IsValidGate,
    `SelectiveEval.MismatchSet,
    `SelectiveEval.MismatchFrac,
    `SelectiveEval.SetFeasible,
    `SelectiveEval.FracFeasible,
    `SelectiveEval.CoupledFeasible,
    `SelectiveEval.clampedPotential,
    `SelectiveEval.kappa,
    `SelectiveEval.kappaStar,
    `SelectiveEval.BBInteractiveProto.Valid,
    `SelectiveEval.runTranscript,
    `SelectiveEval.IsStrictSelectiveIPP,
    `SelectiveEval.IsClosedSelectiveIPP,
    `SelectiveEval.clampedLeafEval,
    `SelectiveEval.robustBudgetCont,
    `SelectiveEval.robustBudgetNaive,
    `SelectiveEval.answerAllContThresh,
    `SelectiveEval.LinearSysFeasible,
    `SelectiveEval.FarkasRefuted,
    `SelectiveEval.KBinRobustAlphaValid,
    `SelectiveEval.KBinRobustLPFeasible,
    `SelectiveEval.twoBinValFun,
    `SelectiveEval.gate2,
    `SelectiveEval.indLoss,
    `SelectiveEval.sampleSupport,
    `SelectiveEval.f2Dot,
    `SelectiveEval.walshChar,
    `SelectiveEval.setIndicator,
    `SelectiveEval.validPairs,
    `SelectiveEval.subspaceComplement,
    `SelectiveEval.affineHyperplane1,
    `SelectiveEval.IsF2Subspace,
    `SelectiveEval.coordZeroSubspace,
    `SelectiveEval.MainTheorem1Spec,
    `SelectiveEval.MainTheorem2Spec,
    `SelectiveEval.MainTheorem3Spec,
    `SelectiveEval.MainTheorem4Spec
  ]
  IO.println "=== Tier 1a: Computable Real/Finset/Spec Defs (standard 3 axioms, computable=true, unsafe=false) ==="
  for userNm in tier1aTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1a] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1a] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1a] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1a] {userNm} disallowed axioms: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1a] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 1b: Choice-free discrete computable defs (strictly [propext, Quot.sound], zero Classical.choice)
  let allowedChoiceFree : List Name := [``propext, ``Quot.sound]
  let tier1bTargets : List Name := [
    `SelectiveEval.treeIntervalAt,
    `SelectiveEval.treeBranchDir,
    `SelectiveEval.emittedList,
    `SelectiveEval.twoBinAssign,
    `SelectiveEval.f2Vec3OfNat,
    `SelectiveEval.adaptedPrefix,
    `SelectiveEval.piSnocEquiv,
    `SelectiveEval.treeNodeDepth,
    `SelectiveEval.extendCoin,
    `SelectiveEval.intervalFromBits,
    `SelectiveEval.piConsEquiv
  ]
  IO.println "=== Tier 1b: Choice-Free Discrete Computable Defs (strictly [propext, Quot.sound], zero choice) ==="
  for userNm in tier1bTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1b] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedChoiceFree.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1b] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1b] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1b] {userNm} axioms outside [propext, Quot.sound]: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1b] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 2: Headline & principal theorems across all 10 proof modules
  let tier2Targets : List Name := [
    -- Master (6)
    `SelectiveEval.mainTheorem1Spec,
    `SelectiveEval.mainTheorem2Spec,
    `SelectiveEval.mainTheorem3Spec,
    `SelectiveEval.mainTheorem4Spec,
    `SelectiveEval.selectiveEvalMaster,
    `SelectiveEval.selectiveEval_universal_summary,
    -- ClampedDescent (7)
    `SelectiveEval.clampedPotential_bounds,
    `SelectiveEval.clampedPotential_abs_sub_le_gamma,
    `SelectiveEval.clampedPotential_expect_abs_le_kappaStar,
    `SelectiveEval.clampedPotential_abs_expect_sub_le_kappaStar,
    `SelectiveEval.treeDescentRejectProb_lb,
    `SelectiveEval.treeDescentRejectProb_honest,
    `SelectiveEval.treeDescentLeafReject_avg_root,
    -- FiniteConcentration (9)
    `SelectiveEval.prodPMF_valid,
    `SelectiveEval.finite_hoeffding_upper,
    `SelectiveEval.finite_hoeffding_lower,
    `SelectiveEval.finite_hoeffding_two_sided,
    `SelectiveEval.martingale_lower_chernoff,
    `SelectiveEval.martingale_upper_bernstein,
    `SelectiveEval.klDiv_prod,
    `SelectiveEval.two_mul_tvDist_sq_le_klDiv,
    `SelectiveEval.binaryKL_le_chiSq,
    -- IPPPhaseTransition (11)
    `SelectiveEval.selectiveClampedBBProto_valid,
    `SelectiveEval.selectiveClampedBBProto_query_local,
    `SelectiveEval.clamped_soundness_given_sample,
    `SelectiveEval.clamped_completeness_given_sample,
    `SelectiveEval.selective_truncation_expect,
    `SelectiveEval.regime1_clamped_ipp,
    `SelectiveEval.regime2_selective_clamped_ipp,
    `SelectiveEval.regime3_impossibility_strict,
    `SelectiveEval.regime3_impossibility_closed,
    `SelectiveEval.selective_ipp_sample_lb,
    `SelectiveEval.mainTheorem1_proved,
    -- RobustBoundaries (12)
    `SelectiveEval.setFeasible_imp_fracFeasible,
    `SelectiveEval.fracFeasible_imp_coupledFeasible,
    `SelectiveEval.lorenzTailVal_div_mono,
    `SelectiveEval.not_coupledFeasible_iff_lorenzDual,
    `SelectiveEval.setFeasible_cont_attained,
    `SelectiveEval.setFeasible_bin_attained,
    `SelectiveEval.robustBudgetNaive_sub_cont,
    `SelectiveEval.robustBudgetBin_lt_cont,
    `SelectiveEval.answerAll_cont_iff,
    `SelectiveEval.answerAll_bin_iff,
    `SelectiveEval.mainTheorem2a_proved,
    `SelectiveEval.mainTheorem2b_proved,
    -- KBinFarkasLP (7)
    `SelectiveEval.farkas_weak,
    `SelectiveEval.farkas_strong_iff,
    `SelectiveEval.kBinRobustAlphaValid_iff_lpFeasible,
    `SelectiveEval.kBinRobustAlphaValid_iff_worstSelectiveRiskFrac,
    `SelectiveEval.worstSelectiveRiskFrac_dilution,
    `SelectiveEval.twoBin_refutation,
    `SelectiveEval.mainTheorem2_proved,
    -- PassiveAmenability (4)
    `SelectiveEval.tailCouplingGate_props,
    `SelectiveEval.passive_selective_amenability_tightening,
    `SelectiveEval.selectiveRisk_unseen_tail_sensitivity,
    `SelectiveEval.mainTheorem3a_proved,
    -- F2FourierCore (7)
    `SelectiveEval.f2Fourier_inversion,
    `SelectiveEval.f2Fourier_plancherel,
    `SelectiveEval.f2Fourier_parseval,
    `SelectiveEval.f2Fourier_triple_conv,
    `SelectiveEval.f2Fourier_energy4_conv,
    `SelectiveEval.blrTripleDensity_eq_card,
    `SelectiveEval.additiveEnergy4_eq_card,
    -- SelfCorrectionPhase (10)
    `SelectiveEval.validPairs_density_ge,
    `SelectiveEval.blrTripleDensity_ge,
    `SelectiveEval.selective_blr_tolerance,
    `SelectiveEval.blrTripleDensity_subspaceComplement,
    `SelectiveEval.even_query_blackout_H1,
    `SelectiveEval.additiveEnergy4_universal_lb,
    `SelectiveEval.affine_coset_three_query_recovery,
    `SelectiveEval.hyperplane1_codim1_extrap_and_blindness,
    `SelectiveEval.affine_coset_codim_ge2_blindness,
    `SelectiveEval.mainTheorem3_proved,
    -- Witnesses (7)
    `SelectiveEval.nv1_witness,
    `SelectiveEval.nv2_witness,
    `SelectiveEval.twoBinLP_farkasRefuted,
    `SelectiveEval.nv3_witness,
    `SelectiveEval.nv4_witness,
    `SelectiveEval.nv5_witness,
    `SelectiveEval.mainTheorem4_proved
  ]
  IO.println "=== Tier 2: Principal Theorems Across All 10 Proof Modules (standard 3 axioms, safe) ==="
  for userNm in tier2Targets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 2] {msg}"
    | .ok (declName, info) =>
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isUns then violations := violations.push s!"[Tier 2] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 2] {userNm} disallowed axioms: {disallowed.toList}"
      if !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T2] {userNm} : {axioms.toList}"

  -- Tier 3: Fail-closed compiler-override, unsafe, and extended meta/IO/partial source guard
  IO.println "=== Tier 3: Exported .lean Compiler-Override, Unsafe & Extended Meta/IO/Partial Source Guard ==="
  let pkgDir : System.FilePath := "SelectiveEval"
  let entries ← pkgDir.readDir
  let mut leanFiles : Array System.FilePath := #["SelectiveEval.lean", "scripts/specification_checks.lean"]
  for entry in entries do
    if entry.fileName.endsWith ".lean" then
      leanFiles := leanFiles.push entry.path
  if leanFiles.size != 13 then
    violations := violations.push
      s!"[Tier 3] expected exactly 13 non-exempt .lean files (11 modules + barrel + specification_checks), found {leanFiles.size}"
  let forbiddenIdents : List String := [
    "unsafe", "implemented_by", "csimp",
    "partial", "initialize", "builtin_initialize", "run_cmd",
    "opaque", "macro", "macro_rules", "syntax"
  ]
  let forbiddenAttrTokens : List String := ["implemented_by", "extern", "csimp"]
  for fp in leanFiles do
    let vBefore := violations.size
    let raw ← IO.FS.readFile fp
    let stripped := AuditHelpers.stripLeanCommentsAndStrings raw
    let toks := AuditHelpers.extractIdentTokens stripped
    for bad in forbiddenIdents do
      if toks.contains bad then
        violations := violations.push s!"[Tier 3] {fp}: forbidden token `{bad}`"
    if AuditHelpers.containsDottedPrefix stripped "IO" none then
      violations := violations.push s!"[Tier 3] {fp}: forbidden token `IO.`"
    if AuditHelpers.containsDottedPrefix stripped "Lean" (some "Elab") then
      violations := violations.push s!"[Tier 3] {fp}: forbidden token `Lean.Elab`"
    for blk in AuditHelpers.extractAttrBlocks stripped do
      let btoks := AuditHelpers.extractIdentTokens blk
      for bad in forbiddenAttrTokens do
        if btoks.contains bad then
          violations := violations.push s!"[Tier 3] {fp}: forbidden compiler attribute `[...{bad}...]`"
    if violations.size == vBefore then
      IO.println s!"  [OK-SRC] {fp} (0 unsafe/implemented_by/extern/csimp/partial/initialize/run_cmd/IO./Lean.Elab/opaque/macro/syntax)"

  if !violations.isEmpty then
    throwError m!"FAIL-CLOSED AUDIT FAILED:\n{String.intercalate "\n" violations.toList}"
  IO.println s!"AXIOM_AUDIT_PASS: Tier 0 (Statement.olean isolated: {stmtDirectCount} Init/Std/Mathlib direct imports, 0 own-pkg transitive, 0 user thms, {stmtIntThmCount} compiler-aux thms, {stmtNonIntCount}/{stmtTotalCount} decls), Tier 1a ({tier1aTargets.length} computable real/spec defs, std axioms), Tier 1b ({tier1bTargets.length} choice-free discrete computable defs, [propext, Quot.sound]), Tier 2 ({tier2Targets.length} principal theorems across 10 proof modules), Tier 3 ({leanFiles.size} non-exempt .lean files clean)."
