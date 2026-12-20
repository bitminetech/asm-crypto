import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerRegisters

set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Reg Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li lift add mov)
open Crypto.Keccak256 (byteLength)
open Crypto.AES128CTR.RISCV64 (decodeChunk)

open Crypto.HMACSHA256.RISCV64 (frameSlot_mem)

namespace PointArgs

theorem preserves (proof : Bool) (p : Placement) (base : BitVec 64) (s : CPU) :
    Preserves s (launch proof p base s) := by
  cases proof <;> constructor <;> simp (config := {decide := true}) [launch,Calls.entered,
    execute,ops,src,dst,li,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.reg,CPU.put]

end PointArgs

namespace Parse
theorem preserves (p : Placement) (base : BitVec 64) (s : CPU) :
    Preserves s (launch p base s) := by
  constructor <;> simp (config := {decide := true}) [launch,Calls.entered,execute,ops,add,mov,
    ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.advance,CPU.reg,CPU.put]

end Parse

variable {s u : CPU} {p : Placement} {base : BitVec 64}

theorem Validate.Stage.preserves {r : PointRow} {args body}
    (run : Validate.Stage r p base s args body u) : Preserves s u := by
  cases run with
  | call start valid actual site inc live path =>
    obtain ⟨_,_,_,res,_⟩ := path.resume actual valid site inc live
    exact (PointArgs.preserves r.proof p base s).trans
      (Preserves.saved res.saved)

theorem Parse.Stage.preserves {r : BlobRow} {args body}
    (run : Parse.Stage r p base s args body u) : Preserves s u :=
  (Parse.preserves p base s).trans
    (Preserves.fixed run.parser.saved)

#print axioms PointArgs.preserves
#print axioms Parse.preserves
#print axioms Validate.Stage.preserves
#print axioms Parse.Stage.preserves
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64
