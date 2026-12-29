import KSAll
import KSAnnularAverage
import KSAnnularLift
import KSAnnularWeights
import KSAnnuli
import KSBoundedAtomTest
import KSCoarse
import KSCommon
import KSCompletion
import KSCompression
import KSDyadic
import KSError
import KSFull
import KSFullSchur
import KSFullSchurCoarse
import KSFullUniversal
import KSGreedy
import KSIntervalFinite
import KSIntervalSeparation
import KSIntervalUniversal
import KSL1Transfer
import KSLinear
import KSLocalAverage
import KSMetric
import KSMoments
import KSNorm
import KSPacking
import KSPermutationCounting
import KSPermutationLinear
import KSPermutationScalar
import KSRandom
import KSResidual
import KSSchur
import KSSchurSeparation
import KSSelection
import KSSeparation
import KSSlack
import KSUniversal
import Lean
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names : Array Name := #[`KSAll, `KSAnnularAverage, `KSAnnularLift, `KSAnnularWeights, `KSAnnuli, `KSBoundedAtomTest, `KSCoarse, `KSCommon, `KSCompletion, `KSCompression, `KSDyadic, `KSError, `KSFull, `KSFullSchur, `KSFullSchurCoarse, `KSFullUniversal, `KSGreedy, `KSIntervalFinite, `KSIntervalSeparation, `KSIntervalUniversal, `KSL1Transfer, `KSLinear, `KSLocalAverage, `KSMetric, `KSMoments, `KSNorm, `KSPacking, `KSPermutationCounting, `KSPermutationLinear, `KSPermutationScalar, `KSRandom, `KSResidual, `KSSchur, `KSSchurSeparation, `KSSelection, `KSSeparation, `KSSlack, `KSUniversal]
  let ok : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  for m in names do
    let some i := env.header.moduleNames.idxOf? m
        | throwError "Module absent {m}"
    let mut count := 0
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | throwError "Declaration absent {m} {n}"
      if ci.isTheorem then
        let ax ← collectAxioms n
        if ax.any (fun a => !ok.contains a) then
          throwError "Unexpected axiom for {n} in {m} {ax}"
        IO.println s!"THEOREM {m} {n} {ax}"
        count := count + 1
    IO.println s!"CHECKED {m} {count}"
    total := total + count
  if total = 0 then throwError "No theorems"
  IO.println s!"PASS {names.size} {total}"
