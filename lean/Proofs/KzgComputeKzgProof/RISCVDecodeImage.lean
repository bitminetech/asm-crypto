import Proofs.KzgComputeKzgProof.RISCVInvocation
import Proofs.KzgFrFromBytes.RISCVEqual
import Proofs.KzgFrToBytes.ARMCall

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace Crypto.Kzg.FrFromBytes.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest (radixSquared digestAt digestValue)
open Crypto.Kzg.FrFromDigest.RISCV64 (frameBase)

/-- Only immutable loader data, independent of the caller's writable buffers. -/
structure PointProofImage (rom : Crypto.Baseline.Region → Prop) (base : Addr) (cpu : CPU) : Prop where
  imagesROM : ∀ i, rom (imageRegion base i)
  constantsROM : rom (constantRegion base)
  radixROM : rom (radixRegion base)
  image : ∀ i : Image, Crypto.Poly1305.RISCV64.loaded i.bytes (i.address base) cpu
  executable : ∀ i : Image, cpu.mem.canExec (i.address base) (byteLength i.bytes + 2) = true
  codeAlign : base.toNat % 2 = 0
  multiplyAlign : (multiplyBase base).toNat % 2 = 0
  radixAlign : (radixRegion base).base.toNat % 8 = 0
  constantAlign : (constantRegion base).base.toNat % 8 = 0
  radix : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  constants : readLimbs cpu.mem (constantRegion base).base = modulusWords
  inverse : cpu.mem.read64 ((constantRegion base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address base) cpu.mem

end Crypto.Kzg.FrFromBytes.RISCV64

namespace Crypto.Kzg.ComputeKzgProof.RISCV64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice_inside regionSlice_valid)
open Crypto.RISCV64 (CPU Addr)

structure DecodeArgs (base : Addr) (s u : CPU) (n : Nat) : Prop where
  pc : u.pc = decodeBase base
  input : u.reg 10#5 = (buffers s n).encoded.base
  output : u.reg 11#5 = (buffers s n).scalar.base

variable {rom : Region → Prop} {base : Addr} {s u : CPU} {n : Nat} {c : Invocation rom base s n}

def DecodeLoaded (c : Invocation rom base s n) : Prop :=
  ∀ u, SameImage rom base s u → u.pc = decodeBase base →
    Crypto.Kzg.FrFromBytes.RISCV64.PointProofImage rom (decodeBase base) u

variable (h : AtCall c u) (a : DecodeArgs base s u n)

include a in
theorem decode_regions :
    Crypto.Kzg.FrFromBytes.RISCV64.inputRegion u = (buffers s n).encoded ∧ Crypto.Kzg.FrFromBytes.RISCV64.outputRegion u = (buffers s n).scalar := by
  unfold Crypto.Kzg.FrFromBytes.RISCV64.inputRegion Crypto.Kzg.FrFromBytes.RISCV64.outputRegion
  rw [a.input,a.output]
  exact ⟨rfl,rfl⟩

include h in
theorem decode_inside : ∀ p, (Crypto.Kzg.FrFromBytes.RISCV64.stackRegion u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.reg 2#5) 224).Contains p → _
  rw [h.stack]
  exact stack_child (used := 112) c.enough (by decide)

include h in
theorem decode_separate : (Crypto.Kzg.FrFromBytes.RISCV64.stackRegion u).Disjoint (localFrame s) := by
  change (stackRegion (u.reg 2#5) 224).Disjoint _
  rw [h.stack]
  exact stack_separate (used := 112) c.enough (by decide)

end Crypto.Kzg.ComputeKzgProof.RISCV64
