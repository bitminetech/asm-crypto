import Proofs.KzgFk20.ARMPublic
import Proofs.KzgFk20.Padding

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def copyPair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64)]

def zeroPair : List Instr := [.stp .W64 .xzr .xzr (.PostIndex .x12 16#64)]
def firstAxis := padOps.take 5
def secondAxis := (padOps.drop 11).take 3
def lastAxis := (padOps.drop 20).take 1
theorem pad_split : pad =
    firstAxis ++ copyPair ++ copyPair ++ copyPair ++
    secondAxis ++ copyPair ++ copyPair ++ copyPair ++
    lastAxis ++ zeroPair ++ zeroPair ++ zeroPair := by decide +kernel

def PairKept (s t : State) :=
  t.status = s.status ∧ t.sp = s.sp ∧ t.readReg64 .x13 = s.readReg64 .x13 ∧
  t.readReg64 .x19 = s.readReg64 .x19 ∧
  t.readReg64 .x20 = s.readReg64 .x20 ∧
  t.readReg64 .x21 = s.readReg64 .x21 ∧
  t.readReg64 .x22 = s.readReg64 .x22 ∧
  t.readReg64 .x23 = s.readReg64 .x23 ∧
  t.readReg64 .x24 = s.readReg64 .x24 ∧
  t.readReg64 .x25 = s.readReg64 .x25

theorem copyPair_effect (s : State)
    (r : s.mem.canRead (s.readReg64 .x11) 8 = true)
    (r' : s.mem.canRead (s.readReg64 .x11 + 8#64) 8 = true)
    (w : s.mem.canWrite (s.readReg64 .x12) 8 = true)
    (w' : s.mem.canWrite (s.readReg64 .x12 + 8#64) 8 = true) :
    let t := runDecoded copyPair s
    PairKept s t ∧ t.pc = s.pc + 8#64 ∧
    t.readReg64 .x11 = s.readReg64 .x11 + 16#64 ∧
    t.readReg64 .x12 = s.readReg64 .x12 + 16#64 ∧
    t.mem = (s.mem.write64 (s.readReg64 .x12) (s.mem.read64 (s.readReg64 .x11))).write64
      (s.readReg64 .x12 + 8#64) (s.mem.read64 (s.readReg64 .x11 + 8#64)) := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x11,Reg.x12] at r r' w w'
  simp (config := {decide := true}) [copyPair,PairKept,runDecoded,execInstWithSvc,execLdp,execStp,
    checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,Memory.readSized,Memory.writeSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    State.setMem,RegFile.read,RegFile.write,Reg.x11,Reg.x12,BitVec.add_assoc,r,r',w,w']
  all_goals rfl

theorem zeroPair_effect (s : State)
    (w : s.mem.canWrite (s.readReg64 .x12) 8 = true)
    (w' : s.mem.canWrite (s.readReg64 .x12 + 8#64) 8 = true) :
    let t := runDecoded zeroPair s
    PairKept s t ∧ t.pc = s.pc + 4#64 ∧
    t.readReg64 .x11 = s.readReg64 .x11 ∧
    t.readReg64 .x12 = s.readReg64 .x12 + 16#64 ∧
    t.mem = (s.mem.write64 (s.readReg64 .x12) 0#64).write64
      (s.readReg64 .x12 + 8#64) 0#64 := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x11,Reg.x12] at w w'
  simp (config := {decide := true}) [zeroPair,PairKept,runDecoded,execInstWithSvc,execLdp,execStp,
    checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,Memory.readSized,Memory.writeSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    State.setMem,RegFile.read,RegFile.write,Reg.x11,Reg.x12,BitVec.add_assoc,w,w']
  all_goals rfl

end Crypto.Kzg.Fk20.ARM64
