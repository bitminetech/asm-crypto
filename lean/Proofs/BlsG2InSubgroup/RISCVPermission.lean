import Proofs.BlsClearCofactor.RISCVPermission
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

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

open Crypto.BlsClearCofactor.RISCV64 (psi_perm psi2_perm)

theorem Physical.perm (path : Physical entry ctx tick m s a e m' t b) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | arithmetic run _ _ => exact run.keeps_permissions p
  | psi _ run _ => exact psi_perm run p
  | psi2 _ run _ => exact psi2_perm run p
  | append _ _ x y => exact y.trans x

#print axioms Physical.perm
end Crypto.BlsG2InSubgroup.RISCV64
