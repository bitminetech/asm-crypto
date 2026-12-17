import Proofs.KzgComputeKzgProof.RISCVInvocation
import Proofs.BlsG1Compress.RISCVInvocation
import Proofs.BlsSkToPk.RISCVCompress

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000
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

structure CommitmentImage (rom : Region → Prop) (base : Addr) (cpu : CPU) : Prop where
  codeROM : ∀ p, codeMember base cpu p → ∃ r, rom r ∧ r.Contains p
  dataROM : ∀ p, constantsMember base cpu p → ∃ r, rom r ∧ r.Contains p
  validCode : ∀ i, (codeArea base cpu i).Valid
  loaded : ∀ i : Image, Loaded i.bytes (i.address base cpu) cpu.mem
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address base cpu) cpu.mem
  codeAligned : ∀ i : Image, (i.address base cpu).toNat % 2 = 0
  affineConstants : AffineConstants base cpu
  signWindow : Window (signLiteral base)
  signModulus : readLimbs cpu.mem (signLiteral base).base = Crypto.BlsFpNeg.modulusWords
  signInverse : cpu.mem.read64 ((signLiteral base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

end Crypto.BlsG1Compress.RISCV64

namespace Crypto.Kzg.ComputeKzgProof.RISCV64
open Crypto.Baseline (Address Region Authority)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.RISCV64 (CPU Addr)

open Crypto.RISCV64.SailPort (RAMWindow)

structure CompressionRAM (s : CPU) (n : Nat) : Prop where
  stack : RAMWindow (stackRegion (localStack s) 1600).base 1600
  point : RAMWindow (buffers s n).point.base 144
  output : RAMWindow (buffers s n).output.base 48

structure CompressArgs (base : Addr) (s u : CPU) (n : Nat) : Prop where
  pc : u.pc = compressBase base
  point : u.reg 10#5 = (buffers s n).point.base
  output : u.reg 11#5 = (buffers s n).dest

variable {rom : Region → Prop} {base : Addr} {s u : CPU} {n : Nat}
    {c : Invocation rom base s n}

def CompressionLoaded (c : Invocation rom base s n) : Prop :=
  ∀ u, SameImage rom base s u → u.pc = compressBase base →
    Crypto.BlsG1Compress.RISCV64.CommitmentImage rom (compressBase base) u

variable (h : AtCall c u) (args : CompressArgs base s u n)
include h in
theorem compress_inside :
    ∀ p, (Crypto.BlsG1Compress.RISCV64.frame u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.reg 2#5) 1600).Contains p → _
  rw [h.stack]
  exact stack_child (used := 112) h.parent.enough (by decide)

include h in
theorem compress_separate :
    (Crypto.BlsG1Compress.RISCV64.frame u).Disjoint (localFrame s) := by
  change (stackRegion (u.reg 2#5) 1600).Disjoint _
  rw [h.stack]
  exact stack_separate (used := 112) h.parent.enough (by decide)

include args in
theorem compress_regions :
    Crypto.BlsG1Compress.RISCV64.input u = (buffers s n).point ∧
    Crypto.BlsG1Compress.RISCV64.output u = (buffers s n).output := by
  unfold Crypto.BlsG1Compress.RISCV64.input Crypto.BlsG1Compress.RISCV64.output
  rw [args.point,args.output]
  exact ⟨rfl,rfl⟩

def compressionCaller (h : AtCall c u) (args : CompressArgs base s u n) (image : CompressionLoaded c)
    (ram : CompressionRAM s n)
    (canonical : Crypto.BlsG1Neg.Valid (Crypto.BlsG1Double.readPoint u.mem (buffers s n).point.base)) :
    Crypto.BlsG1Compress.RISCV64.Caller (compressBase base) := by
  have k := image u h.fixed args.pc
  have a := compress_regions args
  have inside := compress_inside h
  have valid := h.ready
  have rom_shared (p : Address) (z : ∃ r, rom r ∧ r.Contains p) : (scope rom base s n).shared p := by
    obtain ⟨r,hr,hp⟩ := z
    exact .inr (.inr (.inr ⟨r,(.inr (.inr (.inr (.inr (.inr hr))))),hp⟩))
  have no_write (p : Address) (x : (Crypto.BlsG1Compress.RISCV64.scope (compressBase base) u).exclusive p)
      (z : ∃ r, rom r ∧ r.Contains p) : False := by
    apply c.mapping.apart p (rom_shared p z)
    rcases x with out | st
    · rw [a.2] at out
      exact .inr (.inr (.inl out))
    · exact .inl (inside p st)
  have disjoint : (Crypto.BlsG1Compress.RISCV64.input u).Disjoint (Crypto.BlsG1Compress.RISCV64.output u) := by
    rw [a.1,a.2]
    exact fun p hp => valid.outputScratch p ⟨hp.2,valid.point_inside p hp.1⟩
  have si : (Crypto.BlsG1Compress.RISCV64.frame u).Disjoint (Crypto.BlsG1Compress.RISCV64.input u) := by
    rw [a.1]
    exact fun p hp => c.mapping.stackStorage p ⟨inside p hp.1,valid.point_inside p hp.2⟩
  have so : (Crypto.BlsG1Compress.RISCV64.frame u).Disjoint (Crypto.BlsG1Compress.RISCV64.output u) := by
    rw [a.2]
    exact fun p hp => c.mapping.stackOutput p ⟨inside p hp.1,hp.2⟩
  refine {
    cpu := u
    atEntry := args.pc

    alignedReturn := h.link
    alignedStack := h.align
    stackRAM := by unfold Crypto.BlsG1Compress.RISCV64.frame;rw [h.stack];exact ram.stack
    inputWindow := by rw [a.1];exact ⟨valid.point_valid,valid.point_aligned,ram.point⟩
    outputWindow := by rw [a.2];exact ⟨valid.output,valid.alignedOutput,ram.output⟩
    disjoint := disjoint
    stackInput := si
    stackOutput := so

    stackAvailable := Nat.le_trans (by decide) h.room
    noCodeWrite := fun p x y => no_write p x (k.codeROM p y)
    noConstantWrite := fun p x y => no_write p x (k.dataROM p y)
    readInput := by rw [a.1];exact fun p hp => h.read p (.inr (.inr (.inl (valid.point_inside p hp))))
    readOutput := by rw [a.2];exact fun p hp => h.read p (.inr (.inr (.inr (.inl hp))))
    writeOutput := by rw [a.2];exact fun p hp => h.write p (.inr (.inr (.inl hp)))
    readFrame := fun p hp => h.read p (.inr (.inl (inside p hp)))
    writeFrame := fun p hp => h.write p (.inl (inside p hp))
    readConstants := fun p hp => h.read p (.inl (rom_shared p (k.dataROM p hp)))
    canonical := by rw [Crypto.BlsSkToPk.RISCV64.point_read,args.point];exact canonical
    validCode := k.validCode
    loaded := k.loaded
    placement := k.placement
    codeAligned := k.codeAligned
    affineConstants := k.affineConstants
    signWindow := k.signWindow
    signModulus := k.signModulus
    signInverse := k.signInverse
  }

#print axioms compressionCaller
end Crypto.Kzg.ComputeKzgProof.RISCV64
