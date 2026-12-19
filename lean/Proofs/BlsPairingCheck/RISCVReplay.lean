import Proofs.BlsPairingCheck.RISCVPath
import Proofs.AES128CTR.RISCV64Transpose

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsPairingCheck.Image (riscvInstructions)
open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Baseline (BorrowScope)
open Crypto.Keccak256 (byteLength)

structure Placed (start s : CPU) : Prop where
  image : ∀ i : Piece, Loaded i.bytes (i.addr start) s.mem
  exec : ∀ i : Piece, s.mem.canExec (i.addr start) (byteLength i.bytes + 2) = true
  even : ∀ i : Piece, (i.addr start).toNat % 2 = 0

variable {start s : CPU} {sc : BorrowScope}

theorem Placed.grants (placed : Placed start s) : CodeGrants riscvInstructions start.pc s := by
  refine ⟨placed.even .wrapper,?_⟩
  have perm : s.mem.canExec start.pc (byteLength riscvInstructions + 2) = true := placed.exec .wrapper
  exact (allPerm_true_iff _ _ _ _).mpr fun j hj =>
    (allPerm_true_iff _ _ _ _).mp perm j (by omega)

theorem fragment_exact {off : Nat} {ops : List Op} (placed : Placed start s)
    (perm : ScopedPermissions sc s.mem) (checked : checkFragment riscvInstructions off ops = true)
    (pc : s.pc = start.pc + BitVec.ofNat 64 off) (data : DataGrants ops s) :
    Path start sc s (nativeEvents (observations ops s)) (runDecoded ops s) :=
  .wrapper perm (placed.image .wrapper) (placed.exec .wrapper)
    (fragment_replay checked pc (placed.image .wrapper) placed.grants data)

#print axioms Placed.grants
#print axioms fragment_exact

end Crypto.BlsPairingCheck.RISCV64
