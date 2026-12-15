import Proofs.KzgBatchInverse.ARMBody

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)

variable {c d : Context} {s t : State}

open Crypto.HMACSHA256.ARM64 (decodedEvents_append savedRegister)
structure Link (c : Context) : Prop where
  aligned : c.entry.spAligned = true

theorem Answer.returned (a : Answer c s) (k : Link c) : Returned c.entry (zeroed s) := by
  have h := a.regs.ready
  apply exit_effect a.regs.active.saved h.layout.good a.regs.stack k.aligned a.regs.live
  intro j
  have r := caller_region_read _ _ (save_valid h.layout.good)
    (fun p hit => h.read p (.inr (.inr (h.saveArea p hit)))) (8*j.val) 8 (by change 8*j.val+8 ≤ 96;omega)
  rw [h.layout.good.saved_eq] at r
  exact r

theorem Answer.leave (a : Answer c s) (k : Link c) :
    c.Path s (decodedEvents restore s) (exitState s) := by
  apply segment fragments.restoreOK a.regs.pc a.regs.ready.code
  change (exitState s).status = .Running
  rw [exit_eq]
  exact (a.returned k).live

theorem exit_public (same : Public c d) (a : Answer c s) (b : Answer d t) (l : Link c) (r : Link d)
    (link : c.entry.readReg64 .lr = d.entry.readReg64 .lr) :
    decodedEvents restore s = decodedEvents restore t ∧ (decodedEvents restore s).length ≤ 16 := by
  have pc : s.pc = t.pc := by rw [a.regs.pc,b.regs.pc,same.base]
  have sp : s.sp = t.sp := by rw [a.regs.stack,b.regs.stack,same.stack]
  have ok : decodedEvents success s = decodedEvents success t := by
    rw [success_bytes]
    simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
      execInstWithSvc,execMoveWide,State.writeReg,State.writeReg64,State.advancePC,State.setPC,pc,sp]
  have tail : decodedEvents leaveFrame (zeroed s) = decodedEvents leaveFrame (zeroed t) := by
    rw [(a.returned l).events,(b.returned r).events,zero_effect,zero_effect,link]
    simp only [State.advancePC,State.writeReg64,State.setPC,pc,sp]
  constructor
  · rw [restore_split,decodedEvents_append,decodedEvents_append,ok]
    exact congrArg _ tail
  · rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide

end Crypto.Kzg.BatchInverse.ARM64
