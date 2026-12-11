import Proofs.Ed25519PointMul.RISCV64State

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes byteLength)
open Crypto.Ed25519.PublicKey.RISCV64
  (NativeOp nativeInstruction decodeNative CallerText BorrowedSailTrace borrowedFetchOnly)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxRecDepth 14000

theorem special {scope : BorrowScope} {base : Addr} {s : CPU} {op : NativeOp} {off : Nat}
    (site : DecodedBytes decodeNative NativeOp.width instructions 0 off op)
    (packed : ChunkPacked site.bytes) (fit : off + 4 ≤ 384)
    (text : CallerText instructions base 384 s)
    (pc : s.pc = base + BitVec.ofNat 64 off) (even : s.pc.toNat % 2 = 0)
    (permissions : ScopedPermissions scope s.mem)
    (events : op.accesses s = [.fetch s.pc 4]) (valid : op.valid = true) :
    BorrowedSailTrace scope.protected s [[.fetch s.pc 4]] (op.step s) := by
  have fetch : FetchPlacement s.mem s.pc := by
    refine ⟨even, pc.symm ▸ text.ram.offset fit (by decide), ?_⟩
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j hj
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp text.exec _ (by omega)
  have present := (DecodedBytes.live_chunk site text.loaded).1
  have certificate (m : Machine) (profile : DecodeProfile m) :
      ∃ ast, decodeFetched m (instructionBits s.mem s.pc) = some (op.width, .ok ast m) ∧
        nativeInstruction (op.width, ast) = some op :=
    certified_packed_chunk_fetched site text.loaded pc packed (sail_decode m profile _ present)
  exact borrowedFetchOnly fetch events valid certificate permissions

def shiftSite : DecodedBytes decodeNative NativeOp.width instructions 0 204
    (.core (.shiftRight 5 5 6)) where
  before := prefixImage 80
  bytes := instructions[80]!
  after := instructions.drop 81
  partition := by decide +kernel
  address := by decide +kernel
  decoded := by decide +kernel
  size := by decide +kernel

def latchSite : DecodedBytes decodeNative NativeOp.width instructions 0 250
    (.core (.core (.branchNonnegative 18#5 (-78#64)))) where
  before := prefixImage 94
  bytes := instructions[94]!
  after := instructions.drop 95
  partition := by decide +kernel
  address := by decide +kernel
  decoded := by decide +kernel
  size := by decide +kernel

end Crypto.Ed25519.PointMul.RISCV64
