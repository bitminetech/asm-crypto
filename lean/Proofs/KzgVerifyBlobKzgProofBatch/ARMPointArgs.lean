import Proofs.KzgVerifyBlobKzgProofBatch.ARMDispatch
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoops
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReplay

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 9000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay routineImage)
open Calls (program)

def offset (proof : Bool) := if proof then 344 else 224
def slot (proof : Bool) : BitVec 64 := if proof then 8 else 0
def src (proof : Bool) : Reg := if proof then .x22 else .x21
def ops (proof : Bool) : List Instr :=
  [.moveWide .W64 .MOVZ .x9 48 0,
   .dataProc3 .W64 .MADD .x0 .x26 .x9 (src proof),
   .ldr .W64 .X64 false .x9 (.Offset .sp (slot proof)),
   .moveWide .W64 .MOVZ .x10 144 0,
   .dataProc3 .W64 .MADD .x1 .x26 .x10 .x9]

def call (proof : Bool) : Call := (offset proof + 20,"crypto_kzg_validate_g1",-5216)

theorem linked (proof : Bool) {p : Placement} (placed : p ∈ arm64ShaCalls) :
    checkStraightLine (program p) (offset proof) (ops proof) = true ∧ call proof ∈ arm64Calls := by
  have all : arm64ShaCalls.all (fun q =>
      checkStraightLine (program q) (offset proof) (ops proof)) = true := by
    cases proof <;> decide +kernel
  exact ⟨List.all_eq_true.mp all _ placed,by cases proof <;> decide +kernel⟩

def Readable (proof : Bool) (s : State) :=
  s.spAligned = true ∧ s.mem.canRead (s.sp + slot proof) 8 = true

theorem effect (proof : Bool) (s : State) (grant : Readable proof s) :
    let t := runDecoded (ops proof) s
    t.readReg64 .x0 = s.readReg64 .x26 * 48#64 + s.readReg64 (src proof) ∧
    t.readReg64 .x1 = s.readReg64 .x26 * 144#64 + s.mem.read64 (s.sp + slot proof) ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧ t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.pc = s.pc + 20#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  obtain ⟨align,read⟩ := grant
  cases proof <;> simp (config := {decide := true}) [ops,src,slot,runDecoded,execInstWithSvc,
    execDataProc3,execMoveWide,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,Reg.x0,Reg.x1,
    Reg.x9,Reg.x10,Reg.x21,Reg.x22,Reg.x26,State.spAligned] at align read ⊢
  all_goals simp [align,read,BitVec.add_comm,BitVec.mul_comm]
  all_goals rw [BitVec.add_comm 8#64,BitVec.add_assoc]
  all_goals rfl

theorem events (proof : Bool) (s : State) (grant : Readable proof s) :
    decodedEvents (ops proof) s =
      observations s.pc s.sp (s.pc+20#64) [[],[],load (s.sp + slot proof),[]] := by
  obtain ⟨align,read⟩ := grant
  cases proof <;> simp (config := {decide := true}) [ops,src,slot,observations,load,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,execDataProc3,execMoveWide,execLdr,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,
    State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc,State.spAligned] at align read ⊢
  all_goals simp [align,read,BitVec.add_assoc]

theorem same_trace (proof : Bool) (s t : State) (gs : Readable proof s) (gt : Readable proof t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (ops proof) s = decodedEvents (ops proof) t := by
  rw [events _ _ gs,events _ _ gt,pc,sp]

#print axioms linked
#print axioms effect
#print axioms events
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs
