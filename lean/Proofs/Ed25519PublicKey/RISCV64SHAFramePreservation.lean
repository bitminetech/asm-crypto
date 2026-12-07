import Proofs.Ed25519PublicKey.RISCV64SharedSHAFrame
import Proofs.Ed25519PublicKey.RISCV64CallerSHAFinalDispatch

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)

theorem seedPhase_keepsUnwritable {scope : Crypto.Baseline.BorrowScope} {s out : CPU}
    (phase : ScopedSeedPhase scope s out) (rights : ScopedPermissions scope s.mem)
    (p : Addr) (immutable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    out.mem.cells p = s.mem.cells p := by
  obtain ⟨_, trace⟩ := phase rights
  exact SeedBorrowedTrace.keepsUnwritable trace p immutable

end Crypto.Ed25519.PublicKey.RISCV64
