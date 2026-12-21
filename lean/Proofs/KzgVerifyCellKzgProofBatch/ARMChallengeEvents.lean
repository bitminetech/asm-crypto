import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengeEffect

set_option autoImplicit false
set_option maxRecDepth 54000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
open Blocks (Context Path)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (run_append)

variable {c : Context} {l : Layout} {v : Input} {s t u w : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

def events (s : State) := decodedEvents ops s

theorem Start.path (h : Start c l v u p ys ps s) : Path c s (events s) (cpu s) :=
  replay h.done (h.effect.1.2.2.2.2.2.2.2.2.2.trans h.done.live)

theorem header_trace (s t : State) (a : Grants s) (b : Grants t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (work : s.readReg64 .x24 = t.readReg64 .x24) :
    decodedEvents header s = decodedEvents header t := by
  obtain ⟨align,r,q,z,d,e,f,g,j,k,y⟩ := a
  obtain ⟨align2,r2,q2,z2,d',e',f',g',j',k',y'⟩ := b
  simp [State.spAligned] at align align2
  simp [State.readReg64,RegFile.read] at d e f g j k y d' e' f' g' j' k' y' work
  simp (config := {decide := true}) [header,decodedEvents,instructionObservation,dataAccesses,
    execStp,execStr,State.setMem,Memory.writeSized,State.spAligned,align,r,q,z,align2,r2,q2,z2,
    d,e,f,g,j,k,y,d',e',f',g',j',k',y',canWrite_write64,canRead_write64,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,
    execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals simp [pc,sp,work]

theorem setup_trace (s t : State) (a : s.spAligned = true) (b : t.spAligned = true)
    (r : s.mem.canRead (s.sp + 72#64) 8 = true) (q : t.mem.canRead (t.sp + 72#64) 8 = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents setup s = decodedEvents setup t := by
  simp [State.spAligned] at a b
  simp (config := {decide := true}) [setup,decodedEvents,instructionObservation,dataAccesses,
    execLogicalShift,evalLogical,shiftVal,shift64,State.spAligned,a,b,r,q,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,
    execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals simp [pc,sp]

theorem size_trace (s t : State)
    (a : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true)
    (d : t.mem.canRead (t.readReg64 .x0) 8 = true)
    (e : t.mem.canRead (t.readReg64 .x0 + 16#64) 8 = true)
    (f : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (g : t.mem.canWrite (t.readReg64 .x1) 8 = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (r : s.readReg64 .x0 = t.readReg64 .x0)
    (w : s.readReg64 .x1 = t.readReg64 .x1) :
    decodedEvents size s = decodedEvents size t := by
  simp [State.readReg64,RegFile.read] at a b d e f g r w
  simp (config := {decide := true}) [size,decodedEvents,instructionObservation,dataAccesses,
    execDataProc3,execMoveWide,execStr,Memory.writeSized,State.setMem,a,b,d,e,f,g,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,
    execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals simp [pc,sp,r,w]

#print axioms header_trace
#print axioms setup_trace
#print axioms size_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
