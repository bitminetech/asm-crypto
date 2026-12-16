import Proofs.KzgComputeChallenge.RISCVEncodeSpace

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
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

structure ComputeImage (base : Addr) (cpu : CPU) : Prop where
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  fetchSuffix : ∀ (r : Image) (j : Fin 2),
    cpu.mem.read8 (r.address base + BitVec.ofNat 64 (byteLength r.bytes + j.val)) = r.suffix[j.val]!.toBitVec
  executable : ∀ r : Image, cpu.mem.canExec (r.address base) (byteLength r.bytes + 2) = true
  imageAlign : ∀ r : Image, (r.address base).toNat % 2 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  constants : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverse : cpu.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  placement : ∀ r : Image, ChunkCodePlacement r.bytes (r.address base) cpu.mem

end Crypto.Kzg.FrToBytes.RISCV64

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Addr} {s t u v : CPU} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

structure EncodeLoad (c : Invocation rom base s size) : Prop where
  covered : CoversEncode rom base
  placed : ∀ u, SameImage rom base s u → Crypto.Kzg.FrToBytes.RISCV64.ComputeImage (encodeBase base) u

def encodeInput (load : EncodeLoad c) (h : AtCall c u) (a : EncodeArgs base s u size) :
    Crypto.Kzg.FrToBytes.RISCV64.Invocation (encodeBase base) := by
  have img := load.placed u h.fixed
  have cov := load.covered
  refine {
    cpu := u
    pc := a.pc
    inputValid := by rw [a.input_area]; exact h.ready.digest_valid
    outputValid := by rw [a.dest_area]; exact c.mapping.output
    constantsValid := c.mapping.constantsValid _ (rom_listed cov.constants)
    stackValid := a.stack_valid h
    stackInput := a.stack_input h
    stackOutput := a.stack_dest h
    outputInput := a.dest_input h
    inputAlign := by rw [a.input_area]; exact h.ready.digest_aligned
    images := img.images
    fetchSuffix := img.fetchSuffix
    executable := img.executable
    imageAlign := img.imageAlign
    constantsAlign := img.constantsAlign
    constants := img.constants
    inverse := img.inverse
    imageValid := fun r => c.mapping.constantsValid _ (rom_listed (cov.image r))
    stackAlign := h.align
    returnAlign := h.link
    stackRoom := Nat.le_trans (by decide) h.room
    scopeSeparated := a.separated h cov
    readInput := by
      rw [a.input_area]
      exact fun p hp => h.read p (.inr (.inr (.inl (h.ready.digest_inside p hp))))
    readConstants := fun p hp => h.read p (.inl (.inr ⟨_,rom_listed cov.constants,hp⟩))
    readStack := fun p hp => h.read p (.inr (.inl (a.stack_inside h p hp)))
    writeStack := fun p hp => h.write p (.inl (a.inside h.parent p hp))
    writeOutput := by
      rw [a.dest_area]
      exact fun p hp => h.write p (.inr (.inr hp))
  }

#print axioms encodeInput
end Crypto.Kzg.ComputeChallenge.RISCV64
