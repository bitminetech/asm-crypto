import Proofs.Secp256k1Sign.Literal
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


def loadLiteral (j : Literal) : List Instr :=
  let start : List Instr := match j with
    | .square => [addImm .x16 .sp 0]
    | .x => [.adr false .x17 0x17cc]
    | .y => []
    | .z => [.adr false .x17 0x16c8]
  start ++
  [addImm .x13 (if j = .square then .x26 else .x17) (BitVec.ofNat 12 j.src),
   addImm .x14 (if j = .square then .x16 else .sp) (BitVec.ofNat 12 j.dst),
   .ldp .W64 false .x9 .x10 (.Offset .x13 0),.ldp .W64 false .x11 .x12 (.Offset .x13 16),
   .stp .W64 .x9 .x10 (.Offset .x14 0),.stp .W64 .x11 .x12 (.Offset .x14 16)]

theorem literal_bytes (os) :
    span os 70 7 = loadLiteral .square ∧
    span os 77 7 = loadLiteral .x ∧
    span os 84 6 = loadLiteral .y ∧
    span os 90 7 = loadLiteral .z := by
  cases os <;> decide +kernel

def literalBase (s : State) : Literal → BitVec 64
  | .square => s.readReg64 .x26
  | .x => s.pc + 0x17cc#64
  | .y => s.readReg64 .x17
  | .z => s.pc + 0x16c8#64

def literalSize : Literal → BitVec 64
  | .square => 28
  | .x => 28
  | .y => 24
  | .z => 28

def literalPtr (s : State) (j : Literal) := literalBase s j + j.delta

structure LiteralLoaded (j : Literal) (s t : State) : Prop where
  memory : t.mem = writeWords s.mem (s.sp + j.slot) (tagWords s.mem (literalPtr s j)) 4
  pc : t.pc = s.pc + literalSize j
  stack : t.sp = s.sp
  next : j = .x → t.readReg64 .x17 = literalBase s j
  live : t.status = s.status
  saved : ∀ i : BitVec 5, 18#5 ≤ i → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem literal_effect (j : Literal) (s : State) (hr : Reads s.mem (literalPtr s j))
    (hw : WriteBlock s.mem (s.sp + j.slot)) :
    LiteralLoaded j s (runDecoded (loadLiteral j) s) := by
  have a := hr 0
  have b := hr 1
  have c := hr 2
  have d := hr 3
  obtain ⟨e,f,g,h⟩ := hw
  cases j <;> simp [literalPtr,literalBase,Literal.delta,Literal.src,Literal.slot,Literal.dst,State.readReg64,RegFile.read,BitVec.add_assoc] at a b c d e f g h
  all_goals constructor
  all_goals try
    intro i hi
    have n9 : i ≠ 9#5 := by bv_omega
    have n10 : i ≠ 10#5 := by bv_omega
    have n11 : i ≠ 11#5 := by bv_omega
    have n12 : i ≠ 12#5 := by bv_omega
    have n13 : i ≠ 13#5 := by bv_omega
    have n14 : i ≠ 14#5 := by bv_omega
    have n16 : i ≠ 16#5 := by bv_omega
    have n17 : i ≠ 17#5 := by bv_omega
  all_goals simp (config := {decide := true}) [loadLiteral,literalPtr,literalBase,literalSize,Literal.delta,Literal.src,Literal.slot,Literal.dst,runDecoded,writeWords,tagWords,
    addImm,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,execLdp,execStp,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
    State.readReg,State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write,
    Memory.readSized,Memory.writeSized,State.setMem,BitVec.add_assoc,canWrite_write64, *]

theorem LiteralLoaded.relocated {s t : State} {j : Literal} (h : LiteralLoaded j s t) :
    Relocated s.mem t.mem (literalPtr s j) (s.sp + j.slot) := by
  rw [h.memory]
  exact relocate_words _ _ _

theorem literal_public (j : Literal) {s t : State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (pool : s.readReg64 .x26 = t.readReg64 .x26)
    (xy : j = .y → s.readReg64 .x17 = t.readReg64 .x17)
    (rs : Reads s.mem (literalPtr s j)) (rt : Reads t.mem (literalPtr t j))
    (ws : WriteBlock s.mem (s.sp + j.slot)) (wt : WriteBlock t.mem (t.sp + j.slot)) :
    decodedEvents (loadLiteral j) s = decodedEvents (loadLiteral j) t := by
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
  simp [State.readReg64,RegFile.read] at pool xy
  cases j <;> simp at xy <;> simp [literalPtr,literalBase,Literal.delta,Literal.src,Literal.slot,Literal.dst,
    State.readReg64,RegFile.read,BitVec.add_assoc,sp,pc,pool,xy] at a b c d e f g h a1 b1 c1 d1 e1 f1 g1 h1
  all_goals simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
    loadLiteral,Literal.src,Literal.dst,addImm,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,execLdp,execStp,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
    State.readReg,State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write,
    Memory.readSized,Memory.writeSized,State.setMem,BitVec.add_assoc,canWrite_write64, *]

end Crypto.Secp256k1.Sign.ARM64
