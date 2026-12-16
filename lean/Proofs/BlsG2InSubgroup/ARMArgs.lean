import Proofs.BlsG2InSubgroup.ARMCalls

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

def bank (s : State) := locations (s.readReg64 .x20) (s.readReg64 .x21) (s.readReg64 .x19)

structure Keeps (s t : State) (size : Nat) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 size
  live : t.status = s.status
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  src : t.readReg64 .x20 = s.readReg64 .x20
  work : t.readReg64 .x21 = s.readReg64 .x21
  flag : t.readReg64 .x22 = s.readReg64 .x22
  dst : t.readReg64 .x19 = s.readReg64 .x19

theorem Keeps.bank_eq {s t : State} {size : Nat} (h : Keeps s t size) : bank t = bank s := by
  simp only [bank,h.src,h.work,h.dst]

theorem Keeps.trans {s t u : State} {m n : Nat} (a : Keeps s t m) (b : Keeps t u n) :
    Keeps s u (m+n) := by
  exact ⟨by rw [b.pc,a.pc,BitVec.add_assoc,BitVec.ofNat_add],b.live.trans a.live,
    b.stack.trans a.stack,b.memory.trans a.memory,b.src.trans a.src,b.work.trans a.work,b.flag.trans a.flag,b.dst.trans a.dst⟩

theorem set0 (s : State) (i : Slot) :
    let t := runDecoded [arg .x0 i] s
    Keeps s t 4 ∧ t.readReg64 .x0 = bank s i := by
  intro t
  refine ⟨?_, ?_⟩
  all_goals try constructor
  all_goals cases i <;> simp (config := {decide := true}) [t,arg,locations,bank,addrReg,Slot.offset,runDecoded,
      Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,State.readReg,State.readReg64,
      State.writeReg,State.writeReg64,State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,
      addWithCarry64_add,BitVec.add_assoc]

theorem set1 (s : State) (i : Slot) :
    let t := runDecoded [arg .x1 i] s
    Keeps s t 4 ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = bank s i := by
  intro t
  refine ⟨?_, ?_, ?_⟩
  all_goals try constructor
  all_goals cases i <;> simp (config := {decide := true}) [t,arg,locations,bank,addrReg,Slot.offset,runDecoded,
      Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,State.readReg,State.readReg64,
      State.writeReg,State.writeReg64,State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,
      addWithCarry64_add,BitVec.add_assoc]

theorem set2 (s : State) (i : Slot) :
    let t := runDecoded [arg .x2 i] s
    Keeps s t 4 ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 .x2 = bank s i := by
  intro t
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try constructor
  all_goals cases i <;> simp (config := {decide := true}) [t,arg,locations,bank,addrReg,Slot.offset,runDecoded,
      Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,State.readReg,State.readReg64,
      State.writeReg,State.writeReg64,State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,
      addWithCarry64_add,BitVec.add_assoc]

end Crypto.BlsG2InSubgroup.ARM64
