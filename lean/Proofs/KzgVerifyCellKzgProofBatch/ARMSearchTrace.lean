import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchData
import Proofs.KzgVerifyCellKzgProofBatch.ARMArrayStrides

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search.Block

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.BlsExpandMessageXmd.ARM64 (observations)

def accesses (s : State) : Part → List (List DataAccess)
  | .reset => [[⟨true,addr s,8⟩]]
  | .test => [[⟨false,addr s,8⟩],[⟨false,s.sp + 88#64,8⟩],[],[]]
  | .fetch => [[⟨false,s.sp,8⟩],[⟨false,slot s,8⟩]]
  | .advance => [[⟨false,addr s,8⟩],[],[⟨true,addr s,8⟩],[]]
  | .insert => [[⟨false,s.sp,8⟩],[⟨true,slot s,8⟩],[],[⟨true,s.sp + 88#64,8⟩]]
  | .publish => [[⟨false,addr s,8⟩],[⟨false,s.sp + 8#64,8⟩],[⟨true,destination s,8⟩]]

def record (pc sp target : BitVec 64) : List (List DataAccess) → List InstructionObservation
  | [] => []
  | [a] => [⟨pc,target,sp,sp,a⟩]
  | a :: b :: rest => ⟨pc,pc + 4#64,sp,sp,a⟩ :: record (pc+4#64) sp target (b :: rest)

theorem test_trace (s : State)
    (aligned : s.spAligned = true)
    (readI : s.mem.canRead (addr s) 8 = true)
    (readN : s.mem.canRead (s.sp + 88#64) 8 = true) :
    decodedEvents (ops .test) s = record s.pc s.sp (out .test s).pc (accesses s .test) := by
  simp [State.spAligned] at aligned
  unfold addr at readI
  simp (config := {decide := true}) [*,decodedEvents,instructionObservation,dataAccesses,record,accesses,out,ops,load,addr,runDecoded,execAddSubShift,evalAddSub,
    State.setPState,State.setPC,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,State.spAligned,BitVec.add_assoc]
  all_goals split <;> rfl

theorem reset_trace (s : State)
    (aligned : s.spAligned = true)
    (writeI : s.mem.canWrite (addr s) 8 = true) :
    decodedEvents (ops .reset) s = record s.pc s.sp (out .reset s).pc (accesses s .reset) := by
  simp [State.spAligned] at aligned
  unfold addr at writeI
  simp (config := {decide := true}) [*,decodedEvents,instructionObservation,dataAccesses,record,accesses,out,ops,runDecoded,
    addr,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,State.readReg64,
    State.advancePC,State.spAligned,execStr,State.setMem,Memory.writeSized]

theorem advance_trace (s : State)
    (aligned : s.spAligned = true)
    (readI : s.mem.canRead (addr s) 8 = true)
    (writeI : s.mem.canWrite (addr s) 8 = true) :
    decodedEvents (ops .advance) s = record s.pc s.sp (out .advance s).pc (accesses s .advance) := by
  simp [State.spAligned] at aligned
  unfold addr at readI writeI
  simp (config := {decide := true}) [*,decodedEvents,instructionObservation,dataAccesses,record,accesses,out,ops,load,runDecoded,
    addr,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,State.spAligned,execStr,State.setMem,Memory.writeSized,addImm,execAddSubImm,evalAddSub,addWithCarry64_add,State.setPC,BitVec.add_assoc]

theorem fetch_trace (s : State)
    (aligned : s.spAligned = true)
    (readSlot : s.mem.canRead s.sp 8 = true)
    (readPtr : s.mem.canRead (slot s) 8 = true) :
    decodedEvents (ops .fetch) s = record s.pc s.sp (out .fetch s).pc (accesses s .fetch) := by
  simp [State.spAligned] at aligned
  simp [slot,cursor,State.readReg64,RegFile.read] at readPtr
  simp (config := {decide := true}) [*,decodedEvents,instructionObservation,dataAccesses,record,accesses,out,ops,load,runDecoded,
    slot,cursor,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,State.spAligned,extendVal,BitVec.add_assoc]

theorem insert_trace (s : State)
    (aligned : s.spAligned = true)
    (readSlot : s.mem.canRead s.sp 8 = true)
    (writePtr : s.mem.canWrite (slot s) 8 = true)
    (writeN : s.mem.canWrite (s.sp + 88#64) 8 = true) :
    decodedEvents (ops .insert) s = record s.pc s.sp (out .insert s).pc (accesses s .insert) := by
  simp [State.spAligned] at aligned
  simp [slot,cursor,State.readReg64,RegFile.read] at writePtr
  simp (config := {decide := true}) [*,decodedEvents,instructionObservation,dataAccesses,record,accesses,out,ops,load,runDecoded,
    slot,cursor,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,State.spAligned,extendVal,execStr,State.setMem,Memory.writeSized,canWrite_write64,addImm,execAddSubImm,evalAddSub,addWithCarry64_add,BitVec.add_assoc]

theorem publish_trace (s : State)
    (aligned : s.spAligned = true)
    (readI : s.mem.canRead (addr s) 8 = true)
    (readSlot : s.mem.canRead (s.sp + 8#64) 8 = true)
    (writeDest : s.mem.canWrite (destination s) 8 = true) :
    decodedEvents (ops .publish) s = record s.pc s.sp (out .publish s).pc (accesses s .publish) := by
  simp [State.spAligned] at aligned
  simp [addr,destination,row,State.readReg64,RegFile.read] at readI writeDest
  simp (config := {decide := true}) [*,decodedEvents,instructionObservation,dataAccesses,record,accesses,out,ops,load,row,runDecoded,
    destination,addr,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,State.spAligned,extendVal,execStr,State.setMem,Memory.writeSized,BitVec.add_assoc]

end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search.Block
