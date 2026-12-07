import Proofs.SHA512Final.RISCV64LastDispatch
import Proofs.SHA512Blocks.RISCV64OrdinaryLastCompressor

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase forwardEven)
open Crypto.Baseline (BorrowScope)
open Crypto.Reference.SHA512Final (Input)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.SHA512Blocks.RISCV64 (Subcall)

set_option maxRecDepth 16384 in
theorem last_borrow {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    Subcall (lastEntry (lengthReady s input)) 1#64 := by
  let d := last_dispatch entry scope permissions
  obtain ⟨_, prior⟩ := last_dispatch_replays entry scope permissions
  have even : ((lastEntry (lengthReady s input)).reg 1#5).toNat % 2 = 0 :=
    d.link.symm ▸ forwardEven base 240 entry.aligned (by decide)
  exact blocks_borrow entry scope prior d.site d.one even

set_option maxRecDepth 16384 in
theorem last_return_replays {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (lastReturned (lengthReady s input)) := by
  obtain ⟨_, prior⟩ := last_dispatch_replays entry scope permissions
  let sub := last_borrow entry scope permissions
  have rights := permissions.preserved prior.permissions
  obtain ⟨_, native, _, _⟩ := sub.publicTrace sub rights rights ⟨rfl, fun _ _ => rfl⟩
  exact ⟨_, prior.append native⟩

theorem last_return_pc {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    (lastReturned (lengthReady s input)).pc = base + 240#64 :=
  (last_borrow entry scope permissions).abi.pc.trans (last_dispatch entry scope permissions).link

end Crypto.SHA512Final.RISCV64
