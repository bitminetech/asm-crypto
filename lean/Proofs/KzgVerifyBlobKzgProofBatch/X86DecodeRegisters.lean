import Proofs.KzgVerifyBlobKzgProofBatch.X86CallerRegisters

set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk rd record)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.Kzg.FrMul.X86_64 (imul_low)
open Crypto.Keccak256 (byteLength)

open Crypto.Poly1305.X86_64 (step_add_operand)

namespace PointArgs

theorem preserves (proof : Bool) (p : Placement) (base : BitVec 64) (s : Cpu) (live : s.ms = none) :
    Preserves s (launch proof p base s) := by
  cases proof <;> simp only [launch,ops,execute,Bool.false_eq_true,if_true,if_false,
    List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
  case' true => rw [Crypto.Poly1305.X86_64.load_word_effect _ _ _ _ _ live]
  all_goals
    rw [step_imulr .q .rdi _ _ (by exact live) rfl rfl,step_add_operand _ .rdi _ _ (by exact live) rfl,
      step_imulr _ _ _ _ (by exact live) rfl rfl,step_add_operand _ _ _ _ (by exact live) rfl]
    constructor <;> rfl

end PointArgs

namespace Parse
theorem preserves (p : Placement) (base : BitVec 64) (s : Cpu) (live : s.ms = none) :
    Preserves s (launch p base s) := by
  simp only [launch,execute,ops,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg _ _ _ live,Crypto.Poly1305.X86_64.load_word_effect _ _ _ _ _ (by exact live),
    scale,step_shift_reg_nonzero _ _ _ _ (by exact live) (by decide),
    step_add_operand _ _ _ _ (by exact live) rfl,step_lea _ _ _ (by exact live) rfl]
  constructor <;> rfl

end Parse

variable {s u : Cpu} {p : Placement} {base : BitVec 64}  {adx : Bool} {auth : Crypto.Baseline.Authority}

theorem Validate.Stage.preserves {r : PointRow} {args body}
    (run : Validate.Stage r p base adx auth s args body u) : Preserves s u := by
  cases run with
  | call start _ _ _ path =>
    exact (PointArgs.preserves r.proof p base s start.live).trans
      (Preserves.saved path.result.abi.saved)

theorem Parse.Stage.preserves {r : BlobRow} {args body}
    (run : Parse.Stage r p base adx auth s args body u) : Preserves s u :=
  (Parse.preserves p base s run.start.live).trans
    (Preserves.saved run.parser.saved)

#print axioms PointArgs.preserves
#print axioms Parse.preserves
#print axioms Validate.Stage.preserves
#print axioms Parse.Stage.preserves
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64
