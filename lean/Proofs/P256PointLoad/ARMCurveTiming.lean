import Proofs.P256PointLoad.ARMCurveResult
import Proofs.P256PointLoad.ARMParsingTiming

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.P256.ModPow.ARM64 (PublicFlow operations checkedFlow fixedRegisters paired_flow)

set_option maxRecDepth 14000
set_option maxHeartbeats 8000000

private def scanFlow : PublicFlow :=
  fixedRegisters [15] (compareOutput.take 5) ++ fixedRegisters [] (compareOutput.drop 5)

theorem scan_events_public {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (liveS : (runDecoded compareOutput s).status = .Running)
    (liveT : (runDecoded compareOutput t).status = .Running) :
    decodedEvents compareOutput s = decodedEvents compareOutput t := by
  have span : operations scanFlow = compareOutput := by decide +kernel
  have good : checkedFlow [] scanFlow = true := by decide +kernel
  have publicRegisters : PublicRegisters [] s t := ⟨pc, stack, fun _ h => by cases h⟩
  exact span ▸ (paired_flow scanFlow publicRegisters (fun h => by cases h) good
    (span.symm ▸ liveS) (span.symm ▸ liveT)).1

theorem paired_curve_result {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b)
    {s t : State} (left : Computed a s) (right : Computed b t) :
    ∃ events u v, LinkedExecution (imageAt base) s events u ∧ LinkedExecution (imageAt base) t events v ∧
      CurveResult a s u ∧ CurveResult b t v := by
  obtain ⟨eA, scanA, readyA, pcA, codeA, memA, testA, _, obsA⟩ := scan_coordinates left
  obtain ⟨eB, scanB, readyB, pcB, codeB, memB, testB, _, obsB⟩ := scan_coordinates right
  have beforePC := left.pc.trans right.pc.symm
  have stack := (same.current_addresses left.engine right.engine beforePC).stack
  have scanObs := scan_events_public beforePC stack readyA.active readyB.active
  have matchScan := obsA.trans (scanObs.trans obsB.symm)
  obtain ⟨branchA, u, doneA, resultA, _, cA⟩ := select_status readyA pcA codeA testA
  obtain ⟨branchB, v, doneB, resultB, _, cB⟩ := select_status readyB pcB codeB testB
  have afterStack := (same.current_addresses readyA readyB (pcA.trans pcB.symm)).stack
  have matchBranch : branchA = branchB := by
    rw [cA, cB, pcA, pcB, afterStack, same.curve]
  refine ⟨eA ++ branchA, u, v, scanA.append doneA, ?_,
    ⟨resultA.engine, resultA.pc, resultA.status, resultA.memory.trans memA⟩,
    ⟨resultB.engine, resultB.pc, resultB.status, resultB.memory.trans memB⟩⟩
  rw [matchScan, matchBranch]
  exact scanB.append doneB

end Crypto.P256.PointLoad.ARM64
