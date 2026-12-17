import Proofs.KzgG1Fft.ARMEntryTrace

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents_append savedRegister)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset)
variable {c d : Context} {s t : State}


structure Answer (c : Context) (s : State) : Prop where
  ready : Ready c s
  regs : Registers c.req c.frame s
  pc : s.pc = c.base + 232#64
  saved : Saved c.entry s
  output : c.req.Result (view c.entry) (view s)
structure Link (c : Context) : Prop where
  aligned : c.entry.spAligned = true

theorem Answer.returned (a : Answer c s) (k : Link c) : RestoredFrame c.entry (zeroed s) := by
  have h := a.ready
  apply exit_effect a.saved h.layout.good a.regs.stack k.aligned a.regs.live
  intro j
  have r := caller_region_read _ _ (save_valid h.layout.good)
    (fun p hit => h.read p (.inr (h.saveArea p hit))) (8*j.val) 8 (by change 8*j.val+8 ≤ 96;omega)
  rw [h.layout.good.saved_eq] at r
  exact r

theorem Answer.exit_path (a : Answer c s) (k : Link c) :
    c.Path s (decodedEvents leave s) (exitState s) := by
  refine segment fragments.leaveOK a.pc a.ready.code ?_
  change (exitState s).status = .Running
  rw [exit_eq]
  exact (a.returned k).live

theorem exit_public (same : Public c d) (a : Answer c s) (b : Answer d t) (l : Link c) (r : Link d)
    (link : c.entry.readReg64 .lr = d.entry.readReg64 .lr) :
    decodedEvents leave s = decodedEvents leave t ∧ (decodedEvents leave s).length ≤ 16 := by
  have pc : s.pc = t.pc := by rw [a.pc,b.pc,same.base]
  have sp : s.sp = t.sp := by exact a.regs.stack.trans ((congrArg Stack.low same.stack).trans b.regs.stack.symm)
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

structure Result (c : Context) (t : State) : Prop where
  output : c.req.Result (view c.entry) (view t)
  status : t.readReg64 .x0 = 0#64
  pc : t.pc = c.entry.readReg64 .lr
  stack : t.sp = c.entry.sp
  live : t.status = .Running
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = c.entry.readReg64 (savedRegister i.val)

theorem Answer.result (a : Answer c s) (k : Link c) : Result c (exitState s) := by
  have h := a.returned k
  rw [exit_eq]
  refine ⟨?_,h.value.trans (zero_status _),h.pc,h.stack,h.live,h.saved⟩
  unfold view
  rw [h.memory]
  rw [zero_effect]
  exact a.output


#print axioms Answer.result
#print axioms Answer.exit_path
#print axioms exit_public

end Crypto.Kzg.G1Fft.ARM64
