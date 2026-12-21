import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchControl
import Proofs.KzgVerifyCellKzgProofBatch.ARMArrayStrides

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search.Block

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def slot (s : State) := s.mem.read64 (s.sp) + (cursor s <<< 3)
def destination (s : State) := s.mem.read64 (s.sp + 8#64) + (row s <<< 3)

theorem fetch_effect (s : State)
    (aligned : s.spAligned = true)
    (readSlot : s.mem.canRead s.sp 8 = true)
    (readPtr : s.mem.canRead (slot s) 8 = true) :
    let t := out .fetch s
    t.pc = s.pc + 8#64 ∧ Arrays.Keep s t ∧
    t.mem = s.mem ∧
    second t = second s ∧ row t = row s ∧ first t = s.mem.read64 (slot s) := by
  simp [State.spAligned] at aligned
  simp [slot,cursor,State.readReg64,RegFile.read] at readPtr
  simp (config := {decide := true}) [*,out,ops,load,row,second,Arrays.Keep,runDecoded,
    slot,first,cursor,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,State.spAligned,extendVal,BitVec.add_assoc]

theorem insert_effect (s : State)
    (aligned : s.spAligned = true)
    (readSlot : s.mem.canRead s.sp 8 = true)
    (writePtr : s.mem.canWrite (slot s) 8 = true)
    (writeN : s.mem.canWrite (s.sp + 88#64) 8 = true) :
    let t := out .insert s
    t.pc = s.pc + 16#64 ∧ Arrays.Keep s t ∧
    t.mem = (s.mem.write64 (slot s) (second s)).write64 (s.sp + 88#64) (cursor s + 1) ∧
    second t = second s ∧ row t = row s := by
  simp [State.spAligned] at aligned
  simp [slot,cursor,State.readReg64,RegFile.read] at writePtr
  simp (config := {decide := true}) [*,out,ops,load,row,second,Arrays.Keep,runDecoded,
    slot,cursor,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,State.spAligned,extendVal,execStr,State.setMem,Memory.writeSized,canWrite_write64,addImm,execAddSubImm,evalAddSub,addWithCarry64_add,BitVec.add_assoc]

theorem publish_effect (s : State)
    (aligned : s.spAligned = true)
    (readI : s.mem.canRead (addr s) 8 = true)
    (readSlot : s.mem.canRead (s.sp + 8#64) 8 = true)
    (writeDest : s.mem.canWrite (destination s) 8 = true) :
    let t := out .publish s
    t.pc = s.pc + 12#64 ∧ Arrays.Keep s t ∧
    t.mem = s.mem.write64 (destination s) (index s) ∧
    second t = second s ∧ row t = row s := by
  simp [State.spAligned] at aligned
  simp [addr,destination,row,State.readReg64,RegFile.read] at readI writeDest
  simp (config := {decide := true}) [*,out,ops,load,row,second,Arrays.Keep,runDecoded,
    destination,index,addr,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,State.spAligned,extendVal,execStr,State.setMem,Memory.writeSized,BitVec.add_assoc]

theorem reset_effect (s : State)
    (aligned : s.spAligned = true)
    (writeI : s.mem.canWrite (addr s) 8 = true) :
    let t := out .reset s
    t.pc = s.pc + 4#64 ∧ Arrays.Keep s t ∧
    t.mem = s.mem.write64 (addr s) 0 ∧
    second t = second s ∧ row t = row s := by
  simp [State.spAligned] at aligned
  unfold addr at writeI
  simp (config := {decide := true}) [*,out,ops,row,second,Arrays.Keep,runDecoded,
    addr,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,State.readReg64,
    State.advancePC,RegFile.read,State.spAligned,execStr,State.setMem,Memory.writeSized]

theorem advance_effect (s : State)
    (aligned : s.spAligned = true)
    (readI : s.mem.canRead (addr s) 8 = true)
    (writeI : s.mem.canWrite (addr s) 8 = true) :
    let t := out .advance s
    t.pc = s.pc + (-116#64) ∧ Arrays.Keep s t ∧
    t.mem = s.mem.write64 (addr s) (index s + 1) ∧
    second t = second s ∧ row t = row s := by
  simp [State.spAligned] at aligned
  unfold addr at readI writeI
  simp (config := {decide := true}) [*,out,ops,load,row,second,Arrays.Keep,runDecoded,
    addr,index,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,State.spAligned,execStr,State.setMem,Memory.writeSized,addImm,execAddSubImm,evalAddSub,addWithCarry64_add,State.setPC,BitVec.add_assoc]

#print axioms fetch_effect
#print axioms insert_effect
#print axioms publish_effect
#print axioms reset_effect
#print axioms advance_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search.Block
