import Proofs.Secp256k1Sign.MacHeader
import Proofs.Secp256k1Sign.ARMMacCopy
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

def setupMac (kind : HeaderKind) : List Instr :=
  [if kind = .update then .str .B8 .x10 (.Offset .sp 120)
   else .moveWide .W64 .MOVZ .x9 (if kind = .initial then 97 else 32) 0,
   .str .X64 .x9 (.Offset .sp 80),.moveWide .W64 .MOVZ .x9 200 0,.str .X64 .x9 (.Offset .sp 192),
   addImm .x0 .sp 0,addImm .x1 .sp 64,addImm .x2 .sp 192,addImm .x3 .sp 392]

def macKind (j : MacIndex) : HeaderKind :=
  if j.val = 0 then .initial else if j.val = 2 then .update else .value

def setupIndex (j : MacIndex) : Nat := [113,128,147,162,179][j.val]'(by exact j.isLt)

def setupOffset (j : MacIndex) := site (macSite j) - 32

theorem setup_mac_bytes (os) : ∀ j : MacIndex,
    span os (setupIndex j) (setupMac (macKind j)).length = setupMac (macKind j) ∧
    (setupOffset j,setupIndex j,(setupMac (macKind j)).length) ∈ blocks ∧
    setupOffset j + 32 = site (macSite j) := by
  cases os <;> decide +kernel

structure MacWrites (s : State) : Prop where
  align : s.spAligned = true
  sep : s.mem.canWrite (s.sp + 120#64) 1 = true
  len : s.mem.canWrite (s.sp + 80#64) 8 = true
  cap : s.mem.canWrite (s.sp + 192#64) 8 = true

structure MacPrepared (kind : HeaderKind) (s t : State) : Prop where
  memory : t.mem = prepareMac kind s.mem (s.sp) (s.readReg64 .x10) (s.readReg64 .x9)
  pc : t.pc = s.pc + 32#64
  stack : t.sp = s.sp
  key : t.readReg64 .x0 = s.sp
  message : t.readReg64 .x1 = s.sp + 64#64
  scratch : t.readReg64 .x2 = s.sp + 192#64
  output : t.readReg64 .x3 = s.sp + 392#64
  live : t.status = s.status
  saved : ∀ i : BitVec 5, 18#5 ≤ i → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem setup_mac_effect (kind : HeaderKind) (s : State) (w : MacWrites s) :
    MacPrepared kind s (runDecoded (setupMac kind) s) := by
  obtain ⟨al,sep,len,cap⟩ := w
  unfold State.spAligned at al
  cases kind <;> constructor
  all_goals try
    intro i hi
    have n0 : i ≠ 0#5 := by bv_omega
    have n1 : i ≠ 1#5 := by bv_omega
    have n2 : i ≠ 2#5 := by bv_omega
    have n3 : i ≠ 3#5 := by bv_omega
    have n9 : i ≠ 9#5 := by bv_omega
  all_goals simp (config := {decide := true}) [setupMac,prepareMac,HeaderKind.lengthWord,runDecoded,
    addImm,execInstWithSvc,execMoveWide,execAddSubImm,evalAddSub,addWithCarry64_add,execStr,
    State.spAligned,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    State.readReg,State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write,
    Memory.writeSized,State.setMem,BitVec.add_assoc,canWrite_write64,Crypto.ARM64.Imported.canWrite_write8, *]

end Crypto.Secp256k1.Sign.ARM64
