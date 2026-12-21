import Lean
import Lean.Replay
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  unless mods.contains `HalperinConditional do throw <| IO.userError "missing final module"
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut imports : Array Import := #[]
  let mut batches : Array (Name × Array ConstantInfo) := #[]
  let mut skipped := 0
  for m in mods do
    let (data, _) ← readModuleData (← findOLean m)
    batches := batches.push (m, data.constants)
    for i in data.imports do
      if !mods.contains i.module && !imports.any (fun a => a.module == i.module) then
        imports := imports.push i
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
      else if let .axiomInfo _ := ci then
        throw <| IO.userError s!"unexpected project axiom {ci.name}"
      cs := cs.insert ci.name ci
  IO.println s!"Modules {mods.length}, external imports {imports.size}, declarations {cs.size}, unsafe/partial entries {skipped}"
  let env ← importModules imports {}
  for m in mods do
    if env.header.moduleNames.contains m then throw <| IO.userError s!"preloaded {m}"
  IO.println "External environment contains no project module"
  let mut checked := env
  let mut duplicates := 0
  for (m, entries) in batches do
    let mut part : Std.HashMap Name ConstantInfo := {}
    for ci in entries do
      if let some old := checked.toKernelEnv.find? ci.name then
        unless old.type == ci.type do throw <| IO.userError s!"conflict {ci.name}"
        IO.println s!"Repeated name {ci.name}, theorem={ci.isTheorem}"
        duplicates := duplicates + 1
      else
        part := part.insert ci.name ci
    checked ← Lean.Environment.replay part (Lean.Environment.ofKernelEnv checked.toKernelEnv)
    IO.println s!"REPLAY {m}: {part.size}"
  for (name,ci) in cs do
    if !ci.isUnsafe && !ci.isPartial then
      unless (checked.toKernelEnv.find? name).isSome do throw <| IO.userError s!"absent {name}"
  IO.println s!"Previously present entries with identical types: {duplicates}"
  for n in [`Standard.SerreQuotient.equivalent, `Standard.Coeff.uniqueClass, `Standard.collapsePaper, `Standard.halperinPaper, `Standard.FreeCubes.filtered, `Standard.Coeff.unique, `Standard.collapseFHT, `Standard.halperinFHT, `Standard.Singular.canonicalProduct, `Standard.collapseFromSources, `Standard.halperinSources, `R6.C7.propositionC7Sharp, `R6.C7.simultaneousSharp, `R6.C7.propositionC7, `R6.C7.simultaneous, `R6.C7.normal, `R6.C7.short, `Standard.halperin1951, `Standard.halperinLiterature, `Standard.halperin26,
            `Standard.Filtration.stable, `Standard.deltaNormalized, `Standard.cupNormalized, `Standard.finalCollapse, `Standard.finalHalperin, `Standard.finalDifferentials, `Standard.finalSurjective, `Standard.leibniz, `Standard.Filtration.pageRule, `Standard.Filtration.backMul,
            `R6.Statements.mainA, `R6.Statements.mainB, `R6.HalperinConditional.halperin,
            `R6.HalperinConditional.restriction, `R6.CochainMeier.fibreRestriction,
            `Standard.closedLift, `Standard.halperin, `Standard.allDifferentials, `Standard.correct,
            `Standard.restriction, `Standard.fibreSurjective, `Standard.genuineInstance, `Standard.directCollapse, `Standard.cupFiltered, `Standard.Filtration.pageSquared, `Standard.Filtration.liftCriterion] do
    unless (checked.toKernelEnv.find? n).isSome do throw <| IO.userError s!"missing {n}"
    let (_, st) := ((Lean.CollectAxioms.collect n).run checked).run {}
    IO.println s!"{n}: {st.axioms}"
    for a in st.axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throw <| IO.userError s!"nonstandard axiom {a}"
    if [`R6.Statements.mainA, `R6.Statements.mainB].contains n then
      for (dep, _) in cs do
        if dep.toString.startsWith "Standard." && st.visited.contains dep then
          throw <| IO.userError s!"unexpected topology dependency {dep} in {n}"
      IO.println "  PASS no Standard.* project dependencies"
    if [`R6.C7.propositionC7Sharp, `R6.C7.simultaneousSharp, `R6.C7.propositionC7, `R6.C7.simultaneous, `R6.C7.normal, `R6.C7.short].contains n then
      for dep in [`R6.C7.liftPower, `R6.C7.special, `R6.C7.nilLength, `R6.C7.nilStage,
          `R6.C7.pass, `R6.C7.next, `R6.C7.stagePass, `R6.BranchLength.product,
          `R6.Transition.Pass, `R6.C7.common] do
        unless st.visited.contains dep do throw <| IO.userError s!"missing {dep}"
      for dep in [`R6.C7.stageEstimate, `R6.C7.frobBound,
          `R6.C7.separate, `R6.C7.scaling, `R6.C7.minor, `R6.C7.solve] do
        unless st.visited.contains dep == ([`R6.C7.propositionC7Sharp, `R6.C7.simultaneousSharp, `R6.C7.propositionC7, `R6.C7.simultaneous].contains n) do
          throw <| IO.userError s!"incorrect conductor dependency {dep}"
      if [`R6.C7.propositionC7Sharp, `R6.C7.simultaneousSharp].contains n then
        unless st.visited.contains `R6.C7.sharpHeight do throw <| IO.userError "missing sharp height"
        if st.visited.contains `R6.C7.estimate then throw <| IO.userError "coarse estimate used"
      if [`R6.C7.simultaneousSharp, `R6.C7.propositionC7, `R6.C7.simultaneous].contains n then
        unless st.visited.contains `R6.C7.weights do throw <| IO.userError "missing weight identity"
      if [`R6.C7.propositionC7, `R6.C7.simultaneous].contains n then
        unless st.visited.contains `R6.C7.estimate do throw <| IO.userError "missing estimate"
      for dep in [`R6.BranchPass.common, `R6.PowerTransfer.eventuallySmall, `R6.ReducedRow.fromRow,
          `R6.C7.GramExistence, `Standard.halperinLiterature] do
        if st.visited.contains dep then throw <| IO.userError s!"unexpected dependency {dep}"
      IO.println "  PASS explicit power and conductor paths"
    -- The page quotient uses intersections. Stability of the whole
    -- filtration is a separate theorem, checked at its own declaration.
    if [`Standard.Filtration.stable, `Standard.deltaNormalized].contains n then
      unless st.visited.contains `Standard.deltaDegenerate do
        throw <| IO.userError s!"missing degenerate face calculation for {n}"
      IO.println "  reaches Standard.deltaDegenerate"
    if [`Standard.cupNormalized, `Standard.cupFiltered].contains n then
      unless st.visited.contains `Standard.sideDegenerate do
        throw <| IO.userError s!"missing final-coordinate calculation for {n}"
      IO.println "  reaches Standard.sideDegenerate"
    if n == `Standard.collapsePaper then
      for dep in [`Standard.halperinPaper,
          `Standard.halperinFHT,
          `Standard.finiteDirect,
          `Standard.atEveryPoint,
          `Standard.Collar.changeRat,
          `Standard.Collar.changeGroup,
          `Standard.Collar.Moves.join,
          `Standard.Collar.Moves.endpoints,
          `Standard.fibreCompactlyGenerated,
          `Standard.FreeCubes.transport,
          `Standard.FreeCubes.chain,
          `Standard.FreeCubes.inject,
          `Standard.FreeCubes.bounds,
          `Standard.FreeCubes.cyclesEq,
          `Standard.FreeCubes.image,
          `Standard.FreeCubes.facesEval,
          `Standard.SerreQuotient.source,
          `Standard.SerreQuotient.PropositionSix,
          `Standard.SerreQuotient.TheoremThree,
          `Standard.SerreQuotient.toCycles,
          `Standard.SerreQuotient.putShift,
          `Standard.Coeff.cob,
          `Standard.Coeff.LocalH,
          `Standard.Coeff.descent,
          `Standard.Coeff.descentClass,
          `Standard.Coeff.reverse,
          `Standard.Coeff.unbased,
          `Standard.Coeff.localMul,
          `Standard.Coeff.fibreMul,
          `Standard.Coeff.fibreGraph,
          `Standard.Coeff.scalarFormula,
          `Standard.Coeff.graph,
          `Standard.Coeff.value,
          `Standard.VectorCup.product,
          `Standard.VectorCup.exactLeft,
          `Standard.VectorCup.exactRight,
          `Standard.VectorCup.closed,
          `Standard.VectorCup.normal,
          `Standard.VectorCup.globalRule,
          `Standard.VectorCup.localRule,
          `Standard.SerreEight.source,
          `Standard.SerreEight.propositionEight,
          `Standard.SerreEight.multiplicative,
          `Standard.SerreEight.graded,
          `Standard.SerreEight.simple,
          `Standard.SerreEight.generate,
          `Standard.SerreEight.negative,
          `Standard.Shift.onto,
          `Standard.Shift.inject,
          `Standard.Coeff.blockPure,
          `Standard.Coeff.coordinateD,
          `Standard.Coeff.relation,
          `Standard.Coeff.cyclesIff,
          `Standard.Coeff.untwist,
          `Standard.Coeff.trivial,
          `Standard.Coeff.simpleCup,
          `Standard.Coeff.scaled,
          `Standard.Coeff.pureTensor,
          `Standard.Coeff.onto,
          `Standard.Based.detects,
          `Standard.Based.trivialize,
          `Standard.Based.productIff,
          `Standard.ProductUniqueness.uniqueCup,
          `Standard.Singular.finiteTotal,
          `Standard.Singular.duality,
          `Standard.Singular.eulerEquality,
          `Standard.Singular.presentationIff,
          `Standard.Singular.Theta.chain,
          `Standard.Singular.Theta.multiplicative,
          `Standard.SerreLifting.conditionR,
          `Standard.Filtration.canonical,
          `R6.MainA.vanish] do
        unless st.visited.contains dep do throw <| IO.userError s!"missing {dep}"
        IO.println s!"  reaches {dep}"
    if n == `Standard.Singular.canonicalProduct then
      for dep in [`Standard.ProductUniqueness.uniqueSingular, `Standard.Singular.formula] do
        unless st.visited.contains dep do throw <| IO.userError s!"missing {dep}"
        IO.println s!"  reaches {dep}"
    if n == `Standard.collapseFHT then
      for dep in [`Standard.halperinFHT,
          `Standard.halperinSources,
          `Standard.Singular.eulerLawIff,
          `Standard.Singular.presentationIff,
          `Standard.Singular.ellipticity,
          `Standard.Singular.eulerEquality,
          `Standard.Singular.finiteTotal,
          `Standard.Singular.finiteDegree,
          `Standard.Singular.zeroDegree,
          `Standard.Singular.equalRanks,
          `Standard.Singular.duality,
          `Standard.Singular.kernel,
          `Standard.Singular.ontoDual,
          `Standard.Singular.annihilator,
          `Standard.Singular.adjoint,
          `Standard.Singular.square,
          `Standard.Based.productIff,
          `Standard.ProductUniqueness.testOne,
          `Standard.ProductUniqueness.uniqueCup,
          `Standard.ProductUniqueness.tensorGenerators] do
        unless st.visited.contains dep do throw <| IO.userError s!"missing {dep}"
        IO.println s!"  reaches {dep}"
    if n == `Standard.collapseFromSources then
      unless !st.visited.contains `Standard.Ordinary.CochainAssociative do
        throw <| IO.userError "unexpected use of cochain associativity"
      for dep in [`Standard.halperinSources,
          `Standard.halperin1951,
          `Standard.Based.toSerre,
          `Standard.Based.trivialize,
          `Standard.Based.convert,
          `Standard.Based.degree,
          `Standard.Based.plain_pure,
          `Standard.Based.mulLift,
          `Standard.Based.bijective,
          `Standard.Based.liftCycle,
          `Standard.Based.factor,
          `Standard.Singular.classAssoc, `Standard.Singular.AW.associative,
          `Standard.Singular.Theta.chain,
          `Standard.Singular.Theta.multiplicative,
          `Standard.Singular.Theta.inducedMap,
          `Standard.Singular.Theta.cartan,
          `Standard.Singular.structureFromPresentation,
          `Standard.Singular.formula,
          `Standard.Singular.AW.rule,
          `Standard.Singular.AW.invariant,
          `Standard.Singular.AW.killL,
          `Standard.Singular.AW.killR] do
        unless st.visited.contains dep do throw <| IO.userError s!"missing {dep}"
        IO.println s!"  reaches {dep}"
    if n == `Standard.halperin1951 then
      for dep in [`Standard.halperinLiterature, `Standard.Serre1951, `Standard.SerreLifting.conditionR,
          `Standard.SerreLifting.onto, `Standard.SerreLifting.finiteComplex, `Standard.SerreLifting.extend,
          `Standard.SerreLifting.chart, `Standard.SerreLifting.prism, `Standard.SerreLifting.retract] do
        unless st.visited.contains dep do throw <| IO.userError s!"missing {dep}"
        IO.println s!"  reaches {dep}"
    if n == `Standard.halperinLiterature then
      for dep in [`Standard.degenerate, `Standard.normalized, `Standard.Filtration.F,
          `Standard.cupFiltered, `Standard.sideDegenerate,
          `Standard.Singular.weakTransfer, `Standard.Singular.nnTransfer, `Standard.Singular.quotientTransfer, `Standard.Singular.totalMul, `Standard.Singular.aw, `Standard.Singular.mapS, `Standard.Singular.wholePut, `Standard.Singular.chiTransfer, `Standard.halperin26] do
        unless st.visited.contains dep do throw <| IO.userError s!"missing {dep}"
        IO.println s!"  reaches {dep}"
    if n == `Standard.halperin26 then
      for dep in [`R6.MainA.vanish, `R6.MeierDifferential.zero, `Standard.Ordinary.total,
          `Standard.Ordinary.killL, `Standard.Ordinary.killR, `Standard.Ordinary.left,
          `Standard.Ordinary.right, `Standard.Ordinary.assoc, `Standard.Ordinary.expansion,
          `Standard.Filtration.pageRule, `Standard.Filtration.backMul, `Standard.Filtration.Rows.collapse,
          `Standard.transferSC, `Standard.rationalIso, `Standard.groupIso, `Standard.reflectGrade,
          `Standard.Signed.noOdd, `Standard.Signed.unsigned, `Standard.Vertex.convertSecond,
          `Standard.Vertex.faithful, `Standard.Vertex.onto, `Standard.Total.pullProduct,
          `Standard.CWApprox, `Standard.Nonnegative, `Standard.PositiveQuotient, `Standard.WeakCohomology,
          `Standard.Ordinary.Associative, `Standard.Vertex.Serre] do
        unless st.visited.contains dep do throw <| IO.userError s!"missing dependency {dep}"
        IO.println s!"  reaches {dep}"
      for dep in [`Standard.WeakPull, `Standard.Positive, `Standard.WeakInvariant,
          `Standard.SerreE2, `Standard.SerreTheorem, `Standard.SerreWithEdge, `Standard.Pages,
          `Standard.SerreE2Restriction, `Standard.BasedComparison, `Standard.finalHalperin,
          `Standard.halperin, `R6.SerrePage.Passage, `R6.MeierCollapse.Permanent,
          `R6.SerreSpaces.Theory, `R6.SerreInputs.Series, `ReverseAudit.fake] do
        if st.visited.contains dep then throw <| IO.userError s!"unexpected dependency {dep}"
    if [`Standard.finalCollapse, `Standard.finalHalperin, `Standard.finalDifferentials, `Standard.finalSurjective].contains n then
      for dep in [`R6.MainA.vanish, `R6.MeierDifferential.zero, `Standard.obtainPresentation,
          `Standard.deltaSquared, `Standard.Shuffle.globalRule, `Standard.Shuffle.localRule,
          `Standard.cupFiltered, `Standard.Filtration.ruleAt, `Standard.Filtration.leftNull,
          `Standard.Filtration.rightNull, `Standard.Filtration.mul, `Standard.Filtration.pageRule,
          `Standard.Filtration.backMul, `Standard.Filtration.relBack, `Standard.Filtration.backOnto,
          `Standard.Filtration.Frame.fromSum, `Standard.Filtration.Frame.rule, `Standard.Filtration.Rows.collapse,
          `Standard.WeakPull, `Standard.Total.pullProduct, `Standard.weakFromPull,
          `Standard.fibreCompactlyGenerated, `Standard.Second.Comparison, `Standard.Second.block] do
        unless st.visited.contains dep do throw <| IO.userError s!"missing dependency {dep}"
        IO.println s!"  reaches {dep}"
      for dep in [`Standard.SerreTheorem, `Standard.SerreWithEdge, `Standard.Pages,
          `Standard.halperin, `R6.SerrePage.Passage, `R6.MeierCollapse.Permanent,
          `R6.SerreSpaces.Theory, `R6.SerreInputs.Series, `ReverseAudit.fake, `R6.HalperinConditional.halperin] do
        if st.visited.contains dep then throw <| IO.userError s!"unexpected dependency {dep}"
      for dep in [`Standard.BasedComparison, `Standard.SerreE2Restriction, `Standard.columnOnto] do
        unless st.visited.contains dep == (n == `Standard.finalSurjective) do
          throw <| IO.userError s!"edge dependency mismatch {dep}"
    if [`Standard.leibniz, `Standard.Filtration.pageRule, `Standard.Filtration.backMul].contains n then
      for dep in [`Standard.SerreE2, `Standard.BasedComparison, `Standard.SerreTheorem,
          `Standard.WeakPull, `Standard.Nonnegative, `Standard.Positive, `Standard.CWApprox] do
        if st.visited.contains dep then throw <| IO.userError s!"unexpected topology input {dep}"
    if n == `R6.HalperinConditional.halperin || n == `R6.HalperinConditional.restriction then
      for dep in [`R6.MainA.vanish, `R6.EvenFibre.rigid, `R6.MeierDifferential.zero,
                  `R6.SerreSpaces.presentation, `R6.SerreInputs.trivialAction] do
        unless st.visited.contains dep do throw <| IO.userError s!"missing dependency {dep}"
        IO.println s!"  reaches {dep}"
      if n == `R6.HalperinConditional.halperin && st.visited.contains `R6.SerreInputs.EdgeImage then
        throw <| IO.userError "unexpected edge dependency"
    if [`Standard.closedLift, `Standard.halperin, `Standard.allDifferentials, `Standard.correct, `Standard.restriction, `Standard.fibreSurjective].contains n then
      for dep in [`R6.MainA.vanish, `R6.MeierDifferential.zero, `Standard.obtainPresentation,
          `Standard.cup, `Standard.delta, `Standard.H, `Standard.ratPi, `Standard.weak,
          `Standard.cellular, `Standard.Filtration.canonical, `Standard.deltaSquared, `Standard.Filtration.Z, `Standard.Filtration.N] do
        unless st.visited.contains dep do throw <| IO.userError s!"missing {dep}"
        IO.println s!"  reaches {dep}"
      for dep in [`ReverseAudit.fake, `R6.HalperinConditional.halperin, `R6.SerreSpaces.Theory,
          `R6.SerreInputs.Series, `R6.SerreInputs.EdgeImage] do
        if st.visited.contains dep then throw <| IO.userError s!"unexpected {dep}"
      if n != `Standard.restriction && n != `Standard.fibreSurjective && st.visited.contains `Standard.SerreWithEdge then
        throw <| IO.userError "unexpected use of edge theorem"
    if [`Standard.genuineInstance, `Standard.directCollapse, `Standard.cupFiltered, `Standard.Filtration.pageSquared, `Standard.Filtration.liftCriterion].contains n then
      for dep in [`Standard.CWApprox, `Standard.WeakInvariant, `Standard.Nonnegative,
                  `Standard.Positive, `Standard.SerreTheorem, `Standard.SerreWithEdge] do
        if st.visited.contains dep then throw <| IO.userError s!"conditional test depends on {dep}"
  let names := (← IO.FS.lines "audit/results/Names.txt").map String.toName
  unless names.size == 1072 do throw <| IO.userError "unexpected theorem count"
  let mut accum : Lean.CollectAxioms.State := {}
  for n in names do
    unless (checked.toKernelEnv.find? n).any (fun ci => ci.isTheorem) do
      throw <| IO.userError s!"not a theorem {n}"
    let (_, state) := ((Lean.CollectAxioms.collect n).run checked).run accum
    accum := state
  for a in accum.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throw <| IO.userError s!"nonstandard axiom {a}"
  IO.println s!"PASS union of dependencies for {names.size} named theorems: {accum.axioms}"
  IO.println "PASS kernel replay and dependency checks"
