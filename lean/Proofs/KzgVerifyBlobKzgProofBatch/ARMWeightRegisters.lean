import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightMemory

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

theorem fixed (products : Bool) (p : Placement) (base : BitVec 64) (s : State) (access : Granted products s) :
    Preserves s (launch products p base s) ∧
    (launch products p base s).readReg64 .x27 = s.readReg64 .x27 := by
  cases products
  case' true =>
    obtain ⟨align,a,b,c⟩ := access rfl
    simp [State.spAligned] at align
  all_goals refine ⟨?_,?_⟩
  all_goals try constructor
  all_goals simp (config := {decide := true}) [*,launch,Calls.entered,State.setPC,runDecoded,ops,Calculate.indexed,
    execInstWithSvc,execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,execLdr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    State.spAligned,BitVec.add_assoc]

#print axioms fixed
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

open Crypto.Kzg.FrMul.ARM64
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)

theorem childRegisters {base : Address} (c : Invocation base) :
    Preserves c.cpu (Multiply.out c.cpu) ∧
    (Multiply.out c.cpu).readReg64 .x27 = c.cpu.readReg64 .x27 := by
  have saved : RegisterFrame nativeSaved c.cpu (execute c.cpu) :=
    decoded_register_frame nativeSaved code c.cpu (by decide +kernel)
  exact ⟨⟨saved.regs 19#5 (by decide),
    saved.regs 20#5 (by decide),
    saved.regs 21#5 (by decide),
    saved.regs 22#5 (by decide),
    saved.regs 23#5 (by decide),
    saved.regs 24#5 (by decide),
    saved.regs 25#5 (by decide),
    saved.regs 26#5 (by decide)⟩,saved.regs 27#5 (by decide)⟩

theorem Site.registers (h : Site ctx (l.scratch v) v.blobs.size i p s) :
    Preserves s (Multiply.out h.call.cpu) ∧
    (Multiply.out h.call.cpu).readReg64 .x27 = s.readReg64 .x27 := by
  have before : Preserves s h.call.cpu ∧
    h.call.cpu.readReg64 .x27 = s.readReg64 .x27 := by
    rw [h.cpu]
    exact WeightArgs.fixed p ctx.profile ctx.base s h.start.read
  have after := childRegisters h.call
  exact ⟨before.1.trans after.1,after.2.trans before.2⟩

#print axioms childRegisters
#print axioms Site.registers
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage
