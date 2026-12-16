import Proofs.KzgEvaluate.ARMTail
import Proofs.KzgBatchInverse.ARMFinish
namespace Crypto.Kzg.Evaluate.ARM64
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
open Crypto.Kzg.BatchInverse.ARM64 (restore_split success leaveFrame success_bytes zero_effect Returned zero_status)
theorem Ready.saveArea (h : Ready c s) (p : Address) (hp : c.frame.savedArea.Contains p) :
    c.frame.area.Contains p :=
  h.layout.good.inside _ _ (by simp only [Context.frame,layoutAt,Stack.bytes]; decide) p hp

structure AtExit (c : Context) (s : State) : Prop where
  running : Running c s
  pc : s.pc = c.base + 420#64

structure Answer (c : Context) (s : State) : Prop where
  atEnd : AtExit c s
  output : BatchInverse.residue (view s) c.req.result = FrInverse.encodeValue (c.req.answer (view c.entry))
structure Link (c : Context) : Prop where
  aligned : c.entry.spAligned = true

theorem Answer.returned (a : Answer c s) (k : Link c) : Returned c.entry (zeroed s) := by
  have h := a.atEnd.running.active.ready
  apply exit_effect a.atEnd.running.active.saved h.layout.good a.atEnd.running.regs.stack k.aligned a.atEnd.running.live
  intro j
  have r := caller_region_read _ _ (save_valid h.layout.good)
    (fun p hit => h.read p (.inr (h.saveArea p hit))) (8*j.val) 8 (by change 8*j.val+8 ≤ 96;omega)
  rw [h.layout.good.saved_eq] at r
  exact r

theorem Answer.exit_path (a : Answer c s) (k : Link c) :
    c.Path s (decodedEvents leave s) (exitState s) := by
  apply segment fragments.leaveOK a.atEnd.pc a.atEnd.running.active.ready.code
  change (exitState s).status = .Running
  rw [exit_eq,BatchInverse.ARM64.exit_eq]
  exact (a.returned k).live

theorem exit_public (same : Public c d) (a : Answer c s) (b : Answer d t) (l : Link c) (r : Link d)
    (link : c.entry.readReg64 .lr = d.entry.readReg64 .lr) :
    decodedEvents leave s = decodedEvents leave t ∧ (decodedEvents leave s).length ≤ 16 := by
  have pc : s.pc = t.pc := by rw [a.atEnd.pc,b.atEnd.pc,same.base]
  have sp : s.sp = t.sp := by exact a.atEnd.running.regs.stack.trans ((congrArg Stack.low same.stack).trans b.atEnd.running.regs.stack.symm)
  have ok : decodedEvents success s = decodedEvents success t := by
    rw [success_bytes]
    simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
      execInstWithSvc,execMoveWide,State.writeReg,State.writeReg64,State.advancePC,State.setPC,pc,sp]
  have tail : decodedEvents leaveFrame (zeroed s) = decodedEvents leaveFrame (zeroed t) := by
    rw [(a.returned l).events,(b.returned r).events,zeroed,zero_effect,zero_effect,link]
    simp only [State.advancePC,State.writeReg64,State.setPC,pc,sp]
  constructor
  · rw [finish_same,restore_split,decodedEvents_append,decodedEvents_append,ok]
    exact congrArg _ tail
  · rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide

structure Result (s t : State) : Prop where
  output : BatchInverse.residue (view t) (request s).result = FrInverse.encodeValue ((request s).answer (view s))
  status : t.readReg64 .x0 = 0#64
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

theorem Answer.result (a : Answer c s) (k : Link c) : Result c.entry (exitState s) := by
  have h := a.returned k
  rw [exit_eq,BatchInverse.ARM64.exit_eq]
  refine ⟨?_,h.value.trans (zero_status _),h.pc,h.stack,h.live,h.saved⟩
  unfold view
  rw [h.memory]
  unfold zeroed
  rw [zero_effect]
  exact a.output


end Crypto.Kzg.Evaluate.ARM64
