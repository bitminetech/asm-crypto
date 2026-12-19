import Proofs.Secp256k1Sign.SeedBytes
import Proofs.Secp256k1Sign.ARMBlocks

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64 instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open ECDH.ARM64 (Reads)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

def copyKey : List Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .x19 0),.ldp .W64 false .x11 .x12 (.Offset .x19 16),
   addImm .x15 .sp 121, .stp .W64 .x9 .x10 (.Offset .x15 0),.stp .W64 .x11 .x12 (.Offset .x15 16)]

theorem key_copy_bytes (os) : span os 61 5 = copyKey := by cases os <;> decide +kernel

structure KeyCopied (s t : State) : Prop where
  memory : t.mem = writeWords s.mem (s.sp + 121#64) (tagWords s.mem (s.readReg64 .x19)) 4
  pc : t.pc = s.pc + 20#64
  stack : t.sp = s.sp
  live : t.status = s.status
  saved : ∀ i : BitVec 5, 18#5 ≤ i → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem key_copy_effect (s : State) (hr : Reads s.mem (s.readReg64 .x19))
    (hw : WriteBlock s.mem (s.sp + 121#64)) :
    KeyCopied s (runDecoded copyKey s) := by
  have a := hr 0
  have b := hr 1
  have c := hr 2
  have d := hr 3
  obtain ⟨e,f,g,h⟩ := hw
  simp [State.readReg64,RegFile.read,BitVec.add_assoc] at a b c d e f g h
  all_goals constructor
  all_goals try
    intro i hi
    have n9 : i ≠ 9#5 := by bv_omega
    have n10 : i ≠ 10#5 := by bv_omega
    have n11 : i ≠ 11#5 := by bv_omega
    have n12 : i ≠ 12#5 := by bv_omega
    have n15 : i ≠ 15#5 := by bv_omega
  all_goals simp (config := {decide := true}) [runDecoded,writeWords,tagWords,
    copyKey,addImm,execInstWithSvc,execAddSubImm,evalAddSub,
    addWithCarry64_add,execLdp,execStp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
    State.readReg,State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write,
    Memory.readSized,Memory.writeSized,State.setMem,BitVec.add_assoc,canWrite_write64, *]

theorem key_copy_public {s t : State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (key : s.readReg64 .x19 = t.readReg64 .x19)
    (rs : Reads s.mem (s.readReg64 .x19)) (rt : Reads t.mem (t.readReg64 .x19))
    (ws : WriteBlock s.mem (s.sp + 121#64))
    (wt : WriteBlock t.mem (t.sp + 121#64)) :
    decodedEvents copyKey s = decodedEvents copyKey t := by
  have a := rs 0
  have b := rs 1
  have c := rs 2
  have d := rs 3
  have e := rt 0
  have f := rt 1
  have g := rt 2
  have h := rt 3
  obtain ⟨a1,b1,c1,d1⟩ := ws
  obtain ⟨e1,f1,g1,h1⟩ := wt
  simp [State.readReg64,RegFile.read,sp,BitVec.add_assoc] at key a b c d e f g h a1 b1 c1 d1 e1 f1 g1 h1
  rw [key] at a b c d
  all_goals simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
    copyKey,addImm,execInstWithSvc,execAddSubImm,evalAddSub,
    addWithCarry64_add,execLdp,execStp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
    State.readReg,State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write,
    Memory.readSized,Memory.writeSized,State.setMem,BitVec.add_assoc,canWrite_write64, *]

end Crypto.Secp256k1.Sign.ARM64
