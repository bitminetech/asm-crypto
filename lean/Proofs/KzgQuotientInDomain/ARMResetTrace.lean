import Proofs.KzgQuotientInDomain.ARMInvert

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.ARM64.Imported (addWithCarry64_add)

theorem clear_events (s : State) (w : WriteBlock s.mem (s.readReg64 .x19)) :
    decodedEvents clear s =
    [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,
     ⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp,[⟨true,s.readReg64 .x19,8⟩,⟨true,s.readReg64 .x19+8#64,8⟩]⟩,
     ⟨s.pc+8#64,s.pc+12#64,s.sp,s.sp,[⟨true,s.readReg64 .x19+16#64,8⟩,⟨true,s.readReg64 .x19+24#64,8⟩]⟩,
     ⟨s.pc+12#64,s.pc+16#64,s.sp,s.sp,[]⟩] := by
  obtain ⟨a,b,c,d⟩ := w
  rw [clear_bytes]
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at a b c d
  simp (config := {decide := true}) [clearOps,execMoveWide,decodedEvents,instructionObservation,dataAccesses,MemWidth.bytes,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    execStp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,Memory.writeSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.setMem,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,addWithCarry64_add,
    BitVec.sub_eq_add_neg,writeWords,a,b,c,d]

variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}

def clearEvents (s : State) := decodedEvents clear s
def reset (s : State) := runDecoded clear s

theorem reset_trace (h : Running c s) (g : Running d t) (same : Public c d)
    (pc : s.pc = t.pc) : clearEvents s = clearEvents t ∧ (clearEvents s).length ≤ 6 := by
  have out : s.readReg64 .x19 = t.readReg64 .x19 :=
    h.regs.dest.trans ((congrArg Request.result same.req).trans g.regs.dest.symm)
  have sp : s.sp = t.sp :=
    h.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)

  unfold clearEvents
  rw [clear_events s h.write_dest,clear_events t g.write_dest,out,pc,sp]
  exact ⟨rfl,by simp⟩

theorem reset_path (r : Running c s) (pc : s.pc = link c.base .batch) :
    c.Path s (clearEvents s) (reset s) := by
  have a := r.active.ready

  refine segment fragments.clearOK pc a.code ?_
  rw [clear_effect _ r.write_dest]
  exact r.live

end Crypto.Kzg.QuotientInDomain.ARM64
