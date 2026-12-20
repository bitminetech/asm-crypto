import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightMemory

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

theorem fixed (products : Bool) (p : Placement) (base : BitVec 64) (s : CPU) :
    Preserves s (launch products p base s) := by
  cases products <;> constructor <;> simp (config := {decide := true}) [launch,Calls.entered,execute,ops,
    add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.advance,CPU.put,CPU.reg]

#print axioms fixed
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

open Crypto.Kzg.FrMul.RISCV64
open Crypto.RISCV64 (BorrowAgreement)

theorem childRegisters {base : Address} (c : Invocation base) :
    Preserves c.cpu (Multiply.out c.cpu) := by
  obtain ⟨_,path⟩ := Crypto.Kzg.BatchInverse.RISCV64.Multiply.native c
  have result := result_from_agreement c path (BorrowAgreement.refl _ _)
  exact ⟨result.saved 9#5 (by decide),
    result.saved 18#5 (by decide),
    result.saved 19#5 (by decide),
    result.saved 20#5 (by decide),
    result.saved 21#5 (by decide),
    result.saved 22#5 (by decide),
    result.saved 23#5 (by decide),
    result.saved 25#5 (by decide),
    result.saved 26#5 (by decide),
    result.saved 27#5 (by decide),
    result.saved 8#5 (by decide),
    result.saved 24#5 (by decide)⟩

theorem Site.registers (h : Site ctx (l.scratch v) v.blobs.size i p s) :
    Preserves s (Multiply.out h.call.cpu) := by
  have before : Preserves s h.call.cpu := by
    rw [h.cpu]
    exact WeightArgs.fixed p ctx.profile ctx.base s
  have after := childRegisters h.call
  exact before.trans after

#print axioms childRegisters
#print axioms Site.registers
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
