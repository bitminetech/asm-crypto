import Proofs.KzgComputeKzgProof.RISCVInvocation
import Proofs.KzgFrToBytes.RISCVEqual
import Proofs.KzgFrToBytes.ARMCall

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace Crypto.Kzg.FrToBytes.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)

/-- Only immutable loader data, independent of the caller's writable buffers. -/
structure PointProofImage (rom : Crypto.Baseline.Region → Prop) (base : Addr) (cpu : CPU) : Prop where
  imagesROM : ∀ i, rom (imageRegion base i)
  constantsROM : rom (constantsRegion base)
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  fetchSuffix : ∀ (r : Image) (j : Fin 2),
    cpu.mem.read8 (r.address base + BitVec.ofNat 64 (byteLength r.bytes + j.val)) = r.suffix[j.val]!.toBitVec
  executable : ∀ r : Image, cpu.mem.canExec (r.address base) (byteLength r.bytes + 2) = true
  imageAlign : ∀ r : Image, (r.address base).toNat % 2 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  constants : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverse : cpu.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address base) cpu.mem

end Crypto.Kzg.FrToBytes.RISCV64

namespace Crypto.Kzg.ComputeKzgProof.RISCV64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice_inside regionSlice_valid)
open Crypto.RISCV64 (CPU Addr)

structure EncodeArgs (base : Addr) (s u : CPU) (n : Nat) : Prop where
  pc : u.pc = encodeBase base
  input : u.reg 10#5 = (buffers s n).value.base
  output : u.reg 11#5 = (buffers s n).answer.base

variable {rom : Region → Prop} {base : Addr} {s u : CPU} {n : Nat} {c : Invocation rom base s n}

def EncodeLoaded (c : Invocation rom base s n) : Prop :=
  ∀ u, SameImage rom base s u → u.pc = encodeBase base →
    Crypto.Kzg.FrToBytes.RISCV64.PointProofImage rom (encodeBase base) u

variable (h : AtCall c u) (a : EncodeArgs base s u n)

include a in
theorem encode_regions :
    Crypto.Kzg.FrToBytes.RISCV64.inputRegion u = (buffers s n).value ∧ Crypto.Kzg.FrToBytes.RISCV64.outputRegion u = (buffers s n).answer := by
  unfold Crypto.Kzg.FrToBytes.RISCV64.inputRegion Crypto.Kzg.FrToBytes.RISCV64.outputRegion
  rw [a.input,a.output]
  exact ⟨rfl,rfl⟩

include h in
theorem encode_inside : ∀ p, (Crypto.Kzg.FrToBytes.RISCV64.stackRegion u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.reg 2#5) 368).Contains p → _
  rw [h.stack]
  exact stack_child (used := 112) c.enough (by decide)

include h in
theorem encode_separate : (Crypto.Kzg.FrToBytes.RISCV64.stackRegion u).Disjoint (localFrame s) := by
  change (stackRegion (u.reg 2#5) 368).Disjoint _
  rw [h.stack]
  exact stack_separate (used := 112) c.enough (by decide)

end Crypto.Kzg.ComputeKzgProof.RISCV64
