import Proofs.KzgBatchImages.Counts
import Proofs.Poly1305.ARM64Code
import Proofs.ARM64.ImportedRound
import Proofs.ARM64.ImportedArithmetic
import Proofs.BlsExpandMessageXmd.ARMEvents

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3600000

namespace Crypto.Kzg.BatchImages.ARM64.Lengths
open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Keccak256 (byteLength)

structure Site where
  index : Nat
  offset : Nat
  ptr : Reg
  n : Reg

def site : CountField → Site
  | .blobCommitments => ⟨17, 68, .x2, .x25⟩
  | .blobProofs => ⟨20, 80, .x3, .x25⟩
  | .cells => ⟨22, 88, .x22, .x26⟩
  | .cellProofs => ⟨25, 100, .x23, .x26⟩
  | .indices => ⟨28, 112, .x21, .x26⟩
  | .receivedCells => ⟨20, 80, .x21, .x25⟩

def failure : Wrapper → Nat × Nat
  | .blob => (375, 1500)
  | .cell => (470, 1880)
  | .recover => (284, 1136)

def bad (k : CountField) := BitVec.ofNat 64 ((failure k.wrapper).2 - (site k).offset)
def nextPC (_k : CountField) : BitVec 64 := 12

def ops (k : CountField) : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset (site k).ptr 16),
   .addSubShift .W64 .SUBS .xzr .x9 (site k).n .LSL 0,
   .bCond .NE (bad k - 8)]

def report : Instr := .moveWide .W64 .MOVZ .x0 15 0

def bytes : Wrapper → List (Array UInt8)
  | .blob => Crypto.KzgVerifyBlobKzgProofBatch.Image.arm64Instructions
  | .cell => Crypto.KzgVerifyCellKzgProofBatch.Image.arm64Instructions
  | .recover => Crypto.KzgRecoverCellsAndKzgProofs.Image.arm64Instructions

def matchesImage (code : List (Array UInt8)) (k : CountField) : Prop :=
  let f := failure k.wrapper
  byteLength (code.take (site k).index) = (site k).offset ∧
  ((code.drop (site k).index).take 3).mapM decodeChunk =
    some (ops k) ∧
  byteLength (code.take f.1) = f.2 ∧
  ((code.drop f.1).take 1).mapM decodeChunk = some [report]

theorem linked (k : CountField) : matchesImage (bytes k.wrapper) k := by
  cases k <;> unfold matchesImage <;> decide +kernel

def value (s : State) (k : CountField) := s.mem.read64 (s.readReg64 (site k).ptr + 16)
def n (s : State) (k : CountField) := s.readReg64 (site k).n

private theorem zero_eq (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = (x == y) := by
  change ((AddWithCarry64 x (~~~y) true).1 == 0#64) = _
  rw [addWithCarry64_sub]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.sub_eq_iff_eq_add]

theorem effect (s : State) (k : CountField)
    (read : s.mem.canRead (s.readReg64 (site k).ptr + 16) 8 = true) :
    runDecoded (ops k) s =
    ((s.writeReg64 .x9 (value s k)).setPState
      (AddWithCarry64 (value s k) (~~~n s k) true).2).setPC
      (s.pc + if value s k = n s k then nextPC k else bad k) := by
  cases k <;> simp (config := {decide := true}) [ops,site,value,n,bad,nextPC,CountField.wrapper,
    failure,runDecoded,execInstWithSvc,execAddSubShift,evalAddSub,zero_eq,shiftVal,shift64,
    execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.readSized,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,
    State.advancePC,RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,
    Reg.x2,Reg.x3,Reg.x9,Reg.x21,Reg.x22,Reg.x23,Reg.x25,Reg.x26] at read ⊢
  all_goals simp only [read]
  all_goals split <;> simp_all
  all_goals split <;> simp_all [BitVec.add_assoc]

private theorem report_value (s : State) : (runDecoded [report] s).readReg64 .x0 = 15 := by
  simp (config := {decide := true}) [report,runDecoded,execInstWithSvc,execMoveWide,
    State.writeReg,State.writeReg64,State.readReg64,State.advancePC,RegFile.read,RegFile.write]

theorem branch (s : State) (k : CountField)
    (read : s.mem.canRead (s.readReg64 (site k).ptr + 16) 8 = true) :
    let t := runDecoded (ops k) s
    t.pc = s.pc + (if value s k = n s k then nextPC k else bad k) ∧
    t.mem = s.mem ∧ t.status = s.status := by
  dsimp only
  rw [effect s k read]
  exact ⟨rfl,rfl,rfl⟩

theorem mismatch (s : State) (k : CountField) (v : k.Request) (base : BitVec 64)
    (pc : s.pc = base + BitVec.ofNat 64 (site k).offset)
    (read : s.mem.canRead (s.readReg64 (site k).ptr + 16) 8 = true)
    (space : k.Enough v) (actual : (value s k).toNat = k.observed v)
    (expected : (n s k).toNat = k.expected v) (diff : k.observed v ≠ k.expected v) :
    let t := runDecoded (ops k) s
    t.pc = base + BitVec.ofNat 64 (failure k.wrapper).2 ∧
    k.Rejects v ((runDecoded [report] t).readReg64 .x0) ∧ (runDecoded [report] t).mem = s.mem := by
  have ne : value s k ≠ n s k := fun eq => diff (actual.symm.trans ((congrArg BitVec.toNat eq).trans expected))
  obtain ⟨pos,mem,_⟩ := branch s k read
  rw [if_neg ne, pc, BitVec.add_assoc] at pos
  have landing : BitVec.ofNat 64 (site k).offset + bad k = BitVec.ofNat 64 (failure k.wrapper).2 := by
    cases k <;> rfl
  rw [landing] at pos
  dsimp only
  rw [report_value]
  exact ⟨pos,k.unequal v space diff,mem⟩

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

theorem events (s : State) (k : CountField)
    (read : s.mem.canRead (s.readReg64 (site k).ptr + 16) 8 = true) :
    decodedEvents (ops k) s =
      observations s.pc s.sp (runDecoded (ops k) s).pc [load (s.readReg64 (site k).ptr + 16),[]] := by
  cases k <;> simp (config := {decide := true}) [ops,site,
    observations,load,runDecoded,decodedEvents,instructionObservation,dataAccesses,MemWidth.bytes,
    execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,execAddSubShift,shiftVal,shift64,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,State.setPState,State.setPC,
    Reg.x2,Reg.x3,Reg.x21,Reg.x22,Reg.x23] at read ⊢
  all_goals simp [read]
  all_goals split <;> rfl

theorem same_trace (s t : State) (k : CountField)
    (rs : s.mem.canRead (s.readReg64 (site k).ptr + 16) 8 = true)
    (rt : t.mem.canRead (t.readReg64 (site k).ptr + 16) 8 = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (ptr : s.readReg64 (site k).ptr = t.readReg64 (site k).ptr)
    (eq : value s k = n s k ↔ value t k = n t k) :
    decodedEvents (ops k) s = decodedEvents (ops k) t := by
  rw [events s k rs, events t k rt, (branch s k rs).1, (branch t k rt).1, pc, sp, ptr]
  simp only [eq]

#print axioms events
#print axioms same_trace
#print axioms linked
#print axioms effect
#print axioms branch
#print axioms mismatch
end Crypto.Kzg.BatchImages.ARM64.Lengths
