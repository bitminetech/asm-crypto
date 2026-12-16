import Proofs.BlsClearCofactor.RISCVRetirement
import Proofs.BlsG2InSubgroup.RISCVPhysical

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)


open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFpInverse.RISCV64.Standard (linkStep linkInstruction callEvents)
variable {scope : BorrowScope} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}
variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

export Crypto.BlsClearCofactor.RISCV64 (Retirement retire_ops retire_psi retire_affine)

theorem Physical.retirement (run : Physical entry ctx tick m s a e last t b) :
    Retirement ctx.schedule tick m a e last b := by
  induction run with
  | arithmetic _ _ h => exact retire_ops h
  | psi _ _ h => exact (retire_psi h).adapt rfl
  | psi2 _ _ h => exact (retire_affine h).adapt rfl
  | append _ _ x y => exact x.append y

#print axioms Physical.retirement

end Crypto.BlsG2InSubgroup.RISCV64
