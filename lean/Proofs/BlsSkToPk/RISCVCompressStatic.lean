import Proofs.BlsSkToPk.RISCVToCompress

namespace Crypto.BlsG1Compress.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr MemorySchedule)
open Crypto.RISCV64.SailPort (Machine StateAgrees ScalarBoard RAMWindow ChunkCodePlacement)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsFpPow.RISCV64 (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem sk_address (base : Addr) (s t : CPU) (i : Image) : i.address base t = i.address base s := by
  cases i with
  | affine r => cases r <;> rfl
  | _ => rfl

theorem sk_constants (base : Addr) (s t : CPU) (p : Addr) : constantsMember base t p = constantsMember base s p := rfl

structure SkData (base : Addr) (cpu : CPU) : Prop where
  validCode : ∀ i, (codeArea base cpu i).Valid
  loaded : ∀ i : Image, Loaded i.bytes (i.address base cpu) cpu.mem
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address base cpu) cpu.mem
  codeAligned : ∀ i : Image, (i.address base cpu).toNat % 2 = 0
  readConstants : ∀ p, constantsMember base cpu p → cpu.mem.canRead p 1 = true
  affineConstants : AffineConstants base cpu
  signWindow : Window (signLiteral base)
  signModulus : readLimbs cpu.mem (signLiteral base).base = Crypto.BlsFpNeg.modulusWords
  signInverse : cpu.mem.read64 ((signLiteral base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse


end Crypto.BlsG1Compress.RISCV64
