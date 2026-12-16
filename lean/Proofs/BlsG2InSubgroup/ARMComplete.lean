import Proofs.BlsG2InSubgroup.ARMDispatch
import Proofs.BlsG2InSubgroup.ARMFrame

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.HMACSHA256.ARM64 (decodedEvents_length)
open Crypto.BlsG1Double.ARM64 (ReturnFacts)
open Crypto.BlsG2MulNegX.ARM64 (Platform)
open Crypto.BlsG2Mul (Holds)

variable {base : Word} {c d : Invocation base} {s t u v : State} {e f : Trace}
  {n : Site}

structure Complete (c : Invocation base) (s : State) (e : Trace) : Prop where
  path : LinkedExecution base c.cpu e s
  value : s.mem.read64 (c.cpu.readReg64 .x1) = bit (test (inputPoint c.cpu))
  caller : ReturnFacts c.cpu s
  status : s.readReg64 .x0 = 0#64
  platform : Platform c.cpu s


open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)
theorem complete (a : Cursor c 3 s e) :
    Complete c (runDecoded finish s) (e ++ decodedEvents finish s) := by
  have boot := a.emit
  have done := boot.exit.restore
  have path := a.path.append (boot.path.append done.path)
  rw [show finish = output ++ leave from rfl,run_append,decodedEvents_append,a.publish.2]
  refine ⟨path,?_,done.caller,done.status,?_⟩
  · change (finalState (runDecoded output s)).mem.read64 _ = _
    rw [done.memory];exact boot.value
  · have keep := a.platform.trans (finish_frame s)
    rw [show finish = output ++ leave from rfl,run_append] at keep
    exact keep

theorem finish_public (a : Cursor c 3 s e) (b : Cursor d 3 t e) (same : Same c.cpu d.cpu) :
    decodedEvents finish s = decodedEvents finish t := by
  rw [show finish = output ++ leave from rfl,decodedEvents_append,decodedEvents_append,
    a.publish.2,b.publish.2,a.emit.exit.events,b.emit.exit.events]
  simp only [flagEvents,same.stack,same.flag,same.link]

theorem native_pair (c d : Invocation base) (same : Same c.cpu d.cpu) :
    ∃ l r e, e.length ≤ stepsBound ∧ Complete c l e ∧ Complete d r e := by
  obtain ⟨s,t,e,steps,a,b⟩ := run c d same 3 (by decide)
  have done := complete b
  rw [←finish_public a b same] at done
  refine ⟨_,_,_,?_,complete a,done⟩
  rw [stepsBound,List.length_append,decodedEvents_length]
  exact Nat.add_le_add_right steps 37

#print axioms native_pair
end Crypto.BlsG2InSubgroup.ARM64
