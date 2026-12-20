import Proofs.BlsFastAggregateVerifyCached.RISCVNext
import Proofs.BlsFastAggregateVerifyCached.RISCVAddPair
import Proofs.BlsCoreVerifyPoint.RISCVSchedule

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsG2Uncompress.RISCV64 (TextImage linked_stable)

variable {s t u a b entry : CPU} {sc small : BorrowScope} {base top : Addr}
  {e f : Trace} {tick : Nat} {m n : Machine} {ctx : Ambient sc}

open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsCoreVerify.RISCV64.Stages (Allowed Log Realized Scheduled)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsHashToG2Point.RISCV64.Stages (Grants)
open Crypto.Keccak256 (byteLength)
open EthLib.Cryptography.Bls.Signatures (DST)

theorem wrapper_walk (run : Replay base s e t) (image : TextImage riscvInstructions base s) :
    BlsG2Uncompress.RISCV64.Walk s e t := by
  refine .scalar (base := base) image wrapper_sail ?_
  clear image
  induction run with
  | nil => exact .nil _
  | @step a b op tail fetch grant _ ih => exact .step (op := op) fetch grant ih


structure AccessReady (base : Addr) (sc : BorrowScope) (s : CPU) : Prop where
  grants : Grants sc (BlsCoreVerifyPoint.RISCV64.Stages.hashBase (base + BitVec.ofInt 64 CallSite.core.delta)) s
  exec : s.mem.canExec base (byteLength riscvInstructions + 2) = true

theorem AccessReady.keep (p : AccessReady base sc s) (h : t.mem.perm = s.mem.perm) : AccessReady base sc t := by
  refine ⟨p.grants.keep h,?_⟩
  rw [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (congrFun h)]
  exact p.exec

theorem AccessReady.realize (p : AccessReady base sc s) (loaded : CodeLoadedAt base s)
    (path : Replay base s e t) : Realized ctx s (nativeEvents e) t :=
  .hash (.regular (wrapper_walk path ⟨loaded.bytes,p.exec⟩) p.grants)

#print axioms wrapper_walk
#print axioms AccessReady.keep
#print axioms AccessReady.realize

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
