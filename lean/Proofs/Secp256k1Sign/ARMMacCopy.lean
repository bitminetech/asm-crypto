import Proofs.Secp256k1Sign.MacBuffer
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

def saveTag (key : Bool) : List Instr :=
  [addImm .x15 .sp 392,addImm .x16 .sp (if key then 24 else 88),
   .ldp .W64 false .x9 .x10 (.Offset .x15 0),.ldp .W64 false .x11 .x12 (.Offset .x15 16),
   .stp .W64 .x9 .x10 (.Offset .x16 0),.stp .W64 .x11 .x12 (.Offset .x16 16)]

abbrev MacIndex := Fin 5

def macSite (j : MacIndex) : Fin 16 := ⟨j.val,by omega⟩

def replacesKey (j : MacIndex) := decide (j.val = 0 ∨ j.val = 2)

def saveIndex (j : MacIndex) : Nat := [122,137,156,171,188][j.val]'(by exact j.isLt)

def returnOffset (j : MacIndex) := site (macSite j) + 4

theorem save_tag_bytes (os) : ∀ j : MacIndex,
    span os (saveIndex j) 6 = saveTag (replacesKey j) ∧
    (returnOffset j,saveIndex j,6) ∈ blocks ∧
    armX86Operation (macSite j) = .mac := by
  cases os <;> decide +kernel

structure TagSaved (key : Bool) (s t : State) : Prop where
  memory : t.mem = copyTag s.mem (s.sp) key
  pc : t.pc = s.pc + 24#64
  stack : t.sp = s.sp
  live : t.status = s.status
  saved : ∀ i : BitVec 5, 18#5 ≤ i → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem save_tag_effect (key : Bool) (s : State) (hr : Reads s.mem (s.sp + 392#64))
    (hw : WriteBlock s.mem (s.sp + if key then 24#64 else 88#64)) :
    TagSaved key s (runDecoded (saveTag key) s) := by
  have a := hr 0
  have b := hr 1
  have c := hr 2
  have d := hr 3
  obtain ⟨e,f,g,h⟩ := hw
  cases key <;> simp [BitVec.add_assoc] at a b c d e f g h
  all_goals constructor
  all_goals try
    intro i hi
    have n9 : i ≠ 9#5 := by bv_omega
    have n10 : i ≠ 10#5 := by bv_omega
    have n11 : i ≠ 11#5 := by bv_omega
    have n12 : i ≠ 12#5 := by bv_omega
    have n15 : i ≠ 15#5 := by bv_omega
    have n16 : i ≠ 16#5 := by bv_omega
  all_goals simp (config := {decide := true}) [runDecoded,copyTag,writeWords,tagWords,
    saveTag,addImm,execInstWithSvc,execAddSubImm,evalAddSub,
    addWithCarry64_add,execLdp,execStp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
    State.readReg,State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write,
    Memory.readSized,Memory.writeSized,State.setMem,BitVec.add_assoc,canWrite_write64, *]

end Crypto.Secp256k1.Sign.ARM64
