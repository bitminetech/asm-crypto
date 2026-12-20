import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializePayload

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Records (Context Events)




def Keep (s t : State) :=
  t.sp = s.sp ∧
  t.readReg64 .x19 = s.readReg64 .x19 ∧
  t.readReg64 .x20 = s.readReg64 .x20 ∧
  t.readReg64 .x21 = s.readReg64 .x21 ∧
  t.readReg64 .x22 = s.readReg64 .x22 ∧
  t.readReg64 .x23 = s.readReg64 .x23 ∧
  t.readReg64 .x24 = s.readReg64 .x24 ∧
  t.readReg64 .x25 = s.readReg64 .x25 ∧ t.status = s.status

theorem Keep.trans {s t u : State} (h : Keep s t) (g : Keep t u) : Keep s u := by
  unfold Keep at *
  grind

theorem strides_effect (s : State) :
    let t := runDecoded strides s
    Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 16#64 ∧
    t.readReg64 .x9 = s.readReg64 .x23 + 532480#64 ∧
    t.readReg64 .x10 = 144#64 * s.readReg64 .x25 ∧
    t.readReg64 .x11 = s.readReg64 .x25 <<< 5 := by
  simp (config := {decide := true}) [strides,Keep,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,execMoveWide,execDataProc3,execBitfield,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    BitVec.add_assoc]
  all_goals try rfl

#print axioms Keep.trans
#print axioms strides_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
