import Proofs.BlsG1Add.RISCVStandardSerialTrace
import Proofs.BlsG1Add.Curve

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.Baseline
open Crypto.BlsG1Double (pointRegion pointValue onCurve decode)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp2Mul (read_field_agree)

private def stageCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,site) :: rest => (transfer stage site).length+(leafCode stage.operation).length+stageCount rest

private theorem stage_count {s t initial : CPU} {plan : List (Stage × Nat)} {events : List (List Access)}
    (walk : StagesWalk initial plan s events t) : events.length = stageCount plan := by
  induction walk with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.length_append, siteEvents, observations_length, stageCount, ih]

private theorem scan_count (comparison : Bool) (s : CPU) (n : Nat) :
    (scanTrace comparison s n).length = n*(scanCode comparison).length := by
  induction n with
  | zero => simp [scanTrace]
  | succ n ih => simp only [scanTrace, List.length_append, observations_length, aesOps,
      List.length_map, ih, Nat.succ_mul]

private theorem fill_count (s : CPU) (n : Nat) : (fillTrace s n).length = n*fillCode.length := by
  induction n with
  | zero => simp [fillTrace]
  | succ n ih => simp only [fillTrace, List.length_append, observations_length, aesOps,
      List.length_map, ih, Nat.succ_mul]

private theorem loop_count (s : CPU) (n : Nat) : (loopTrace s n).length = n * iterationCode.length := by
  induction n with
  | zero => simp [loopTrace]
  | succ n ih => simp only [loopTrace, List.length_append, observations_length, aesOps,
      List.length_map, ih, Nat.succ_mul]

private def probeCount (p : Probe) := p.setup.length+6*(scanCode p.compare).length+p.finish.length

def scalarAddCount := capture.length+stageCount sites+enterDoubleCode.length+
  BlsG1Double.Standard.RISCV64.traceBound+enterSelectCode.length+selectorEntryCode.length+
  (probeCount .sameS+probeCount .sameU+probeCount .secondZero+probeCount .firstZero+
    setupFill.length+6*fillCode.length+setupLoop.length+18 * iterationCode.length+selectorReturn.length)+
  resultCopySetup.length+18*BlsFp12Conjugate.RISCV64.copyLoop.length+release.length

theorem scalar_add_count {base : Addr} {c : Invocation base} {out : CPU} {events : List (List Access)}
    (trace : Transcript c out events) : events.length = scalarAddCount := by
  obtain ⟨_,_,_,_,front,_,_,_,_,_,_,rfl⟩ := trace.parts
  obtain ⟨_, _, _, _, _, _, _, stages, _, _, _, _, child, _, _, rfl⟩ := front.stages
  have copied (s : CPU) (n : Nat) :
      (BlsFp12Conjugate.RISCV64.loopObservations s n).length = n*BlsFp12Conjugate.RISCV64.copyLoop.length := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [BlsFp12Conjugate.RISCV64.loopObservations,List.length_append,observations_length,
        ih,Nat.succ_mul]
  simp only [scalarAddCount,resultCopyTrace,copied,selectTrace, prepTrace, scanTraceAll, probeTrace, probeCount, List.length_append,
    observations_length, aesOps, List.length_map, stage_count stages, BlsG1Double.Standard.RISCV64.transcript_count child,
    scan_count, fill_count, loop_count]
  omega

end Crypto.BlsG1Add.Standard.RISCV64
