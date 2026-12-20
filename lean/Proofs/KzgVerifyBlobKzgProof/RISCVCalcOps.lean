import Proofs.KzgVerifyBlobKzgProof.RISCVCalculation
import Proofs.KzgVerifyBlobKzgProof.RISCVArgs

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Wrapper.Follow

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift)
open Crypto.Poly1305.RISCV64 (CodeGrants Op execute observations)
open Crypto.KzgVerifyBlobKzgProof.Image

open Crypto.BlsXmd.RISCV64 (ld li)

open Crypto.BlsXmd.RISCV64 (add)


def calcOps : Calculation → List Op
  | .challenge => [add 13 24 288,mov 10 18,mov 11 19,lift (.lui 5 139264),add 5 5 (-1024),
      ins (.add 12 23 5),lift (.lui 5 131072),add 5 5 168,ins (.store .double 5 12 0)]
  | .evaluate => [add 13 24 320,mov 11 23,add 10 24 288,lift (.lui 5 139264),add 5 5 (-1024),
      ins (.add 12 23 5),lift (.lui 14 393216),ins (.store .double 14 12 0) 2]

theorem calc_checked (c : Calculation) :
    checkFragment (argPC c) ((calcOps c).map Crypto.AES128CTR.RISCV64.Op.core) = true := by
  cases c <;> decide +kernel

#print axioms calc_checked

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Wrapper.Follow
