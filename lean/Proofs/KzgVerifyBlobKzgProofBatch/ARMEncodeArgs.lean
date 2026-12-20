import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

def offset (y : Bool) : Nat := if y then 500 else 484
def call (y : Bool) : Call := (offset y + 12,"crypto_kzg_fr_to_bytes",-7424)
def slot (y : Bool) : BitVec 64 := if y then 24 else 16

def ops (y : Bool) : List Instr :=
  [.addSubImm .W64 .ADD .x1 .x28 (if y then 80 else 48) false,
    .ldr .W64 .X64 false .x9 (.Offset .sp (slot y)),Calculate.indexed .x0 .x9]

def checked (p : Placement) (y : Bool) :=
  checkStraightLine (Calls.program p) (offset y) (ops y)

theorem linked (y : Bool) {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checked p y = true ∧ call y ∈ arm64Calls := by
  have all : arm64ShaCalls.all (fun q => checked q y) = true := by cases y <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases y <;> decide +kernel⟩

def Granted (y : Bool) (s : State) :=
  ((s.sp &&& 15#64) == 0#64) = true ∧ s.mem.canRead (s.sp+slot y) 8 = true

def arg0 (y : Bool) (s : State) := s.mem.read64 (s.sp+slot y) + (s.readReg64 .x26 <<< 5)
def arg1 (y : Bool) (s : State) := s.readReg64 .x28 + if y then 80#64 else 48#64

theorem effect (y : Bool) (s : State) (access : Granted y s) :
    let t := runDecoded (ops y) s
    t.readReg64 .x0 = arg0 y s ∧ t.readReg64 .x1 = arg1 y s ∧
    t.pc = s.pc + 12#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  obtain ⟨align,read⟩ := access
  have aligned := beq_iff_eq.mp align
  cases y <;> simp (config := {decide := true}) [runDecoded,ops,Calculate.indexed,slot,arg0,arg1,
    execInstWithSvc,execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,execLdr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    State.spAligned,BitVec.add_assoc,aligned] at read ⊢
  all_goals simp [read,BitVec.add_assoc]

open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem same_trace (y : Bool) (s t : State) (ls : Granted y s) (lt : Granted y t)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents (ops y) s = decodedEvents (ops y) t := by
  obtain ⟨align,first⟩ := ls
  obtain ⟨other,one⟩ := lt
  have aligned := beq_iff_eq.mp align
  have alt := beq_iff_eq.mp other
  cases y <;> simp (config := {decide := true}) [ops,Calculate.indexed,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubShift,execAddSubImm,
    evalAddSub,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,State.writeReg,State.writeReg64,State.advancePC,State.spAligned,
    BitVec.add_assoc,aligned,first,alt,one,pc]
  all_goals simp [stack]

#print axioms same_trace
#print axioms linked
#print axioms effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
