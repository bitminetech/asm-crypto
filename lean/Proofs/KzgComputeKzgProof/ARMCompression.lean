import Proofs.KzgComputeKzgProof.ARMInvocation
import Proofs.BlsG1Compress.ARMInvocation
import Proofs.BlsSkToPk.ARMCompress

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000
namespace Crypto.BlsG1Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

structure CommitmentImage (rom : Region → Prop) (base : Address) (cpu : State) : Prop where
  codeROM : ∀ p, codeMember base p → ∃ r, rom r ∧ r.Contains p
  dataROM : ∀ p, poolMember base p → ∃ r, rom r ∧ r.Contains p
  alignedPC : base.toNat % 4 = 0
  validCode : ∀ i, (Image.area base i).Valid
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  affineConstants : AffineConstants base cpu
  signLiteralValid : (signLiteral base).Valid
  signLiteralAligned : (signLiteral base).base.toNat % 8 = 0
  signModulus : readWords cpu.mem (signLiteral base).base = Crypto.BlsFpNeg.modulusWords
  signInverse : cpu.mem.read64 ((signLiteral base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

end Crypto.BlsG1Compress.ARM64

namespace Crypto.Kzg.ComputeKzgProof.ARM64
open Crypto.Baseline (Address Region Authority)
open Crypto.HMACSHA256 (stackRegion)
open Arm64 (State)

structure CompressArgs (base : Word) (s u : State) (n : Nat) : Prop where
  pc : u.pc = compressBase base
  point : u.readReg64 .x0 = (buffers s n).point.base
  output : u.readReg64 .x1 = (buffers s n).dest

variable {rom : Region → Prop} {base : Word} {s u : State} {n : Nat}
    {c : Invocation rom base s n}

def CompressionLoaded (c : Invocation rom base s n) : Prop :=
  ∀ u, SameImage rom base s u → u.pc = compressBase base →
    Crypto.BlsG1Compress.ARM64.CommitmentImage rom (compressBase base) u

variable (h : AtCall c u) (args : CompressArgs base s u n)
include h in
theorem compress_inside :
    ∀ p, (Crypto.BlsG1Compress.ARM64.frame u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.sp) 1488).Contains p → _
  rw [h.stack]
  exact stack_child (used := 96) h.parent.enough (by decide)

include h in
theorem compress_separate :
    (Crypto.BlsG1Compress.ARM64.frame u).Disjoint (localFrame s) := by
  change (stackRegion (u.sp) 1488).Disjoint _
  rw [h.stack]
  exact stack_separate (used := 96) h.parent.enough (by decide)

include args in
theorem compress_regions :
    Crypto.BlsG1Compress.ARM64.input u = (buffers s n).point ∧
    Crypto.BlsG1Compress.ARM64.output u = (buffers s n).output := by
  unfold Crypto.BlsG1Compress.ARM64.input Crypto.BlsG1Compress.ARM64.output
  rw [args.point,args.output]
  exact ⟨rfl,rfl⟩

def compressionCaller (h : AtCall c u) (args : CompressArgs base s u n) (image : CompressionLoaded c)

    (canonical : Crypto.BlsG1Neg.Valid (Crypto.BlsG1Double.readPoint u.mem (buffers s n).point.base)) :
    Crypto.BlsG1Compress.ARM64.Caller (compressBase base) := by
  have k := image u h.fixed args.pc
  have a := compress_regions args
  have inside := compress_inside h
  have valid := h.ready
  have rom_shared (p : Address) (z : ∃ r, rom r ∧ r.Contains p) : (scope rom base s n).shared p := by
    obtain ⟨r,hr,hp⟩ := z
    exact .inr (.inr (.inr ⟨r,(.inr (.inr hr)),hp⟩))
  have no_write (p : Address) (x : (Crypto.BlsG1Compress.ARM64.scope (compressBase base) u).exclusive p)
      (z : ∃ r, rom r ∧ r.Contains p) : False := by
    apply c.mapping.apart p (rom_shared p z)
    rcases x with out | st
    · rw [a.2] at out
      exact .inr (.inr (.inl out))
    · exact .inl (inside p st)
  have disjoint : (Crypto.BlsG1Compress.ARM64.input u).Disjoint (Crypto.BlsG1Compress.ARM64.output u) := by
    rw [a.1,a.2]
    exact fun p hp => valid.outputScratch p ⟨hp.2,valid.point_inside p hp.1⟩
  have si : (Crypto.BlsG1Compress.ARM64.frame u).Disjoint (Crypto.BlsG1Compress.ARM64.input u) := by
    rw [a.1]
    exact fun p hp => c.mapping.stackStorage p ⟨inside p hp.1,valid.point_inside p hp.2⟩
  have so : (Crypto.BlsG1Compress.ARM64.frame u).Disjoint (Crypto.BlsG1Compress.ARM64.output u) := by
    rw [a.2]
    exact fun p hp => c.mapping.stackOutput p ⟨inside p hp.1,hp.2⟩
  refine {
    cpu := u
    atEntry := args.pc

    live := h.live
    alignedInput := by rw [a.1];exact valid.point_aligned
    alignedOutput := by rw [a.2];exact valid.alignedOutput
    validInput := by rw [a.1];exact valid.point_valid
    validOutput := by rw [a.2];exact valid.output

    alignedSP := by simp [Arm64.State.spAligned,Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask h.align]
    alignedReturn := h.link
    apart := disjoint
    stackInput := fun p hp => si p ⟨hp.2,hp.1⟩
    stackOutput := fun p hp => so p ⟨hp.2,hp.1⟩

    stackAvailable := Nat.le_trans (by decide) h.room
    noCodeWrite := fun p x y => no_write p x (k.codeROM p y)
    noConstantWrite := fun p x y => no_write p x (k.dataROM p y)
    readInput := by rw [a.1];exact fun p hp => h.read p (.inr (.inr (.inl (valid.point_inside p hp))))
    readOutput := by rw [a.2];exact fun p hp => h.read p (.inr (.inr (.inr (.inl hp))))
    writeOutput := by rw [a.2];exact fun p hp => h.write p (.inr (.inr (.inl hp)))
    readFrame := fun p hp => h.read p (.inr (.inl (inside p hp)))
    writeFrame := fun p hp => h.write p (.inl (inside p hp))
    readConstants := fun p hp => h.read p (.inl (rom_shared p (k.dataROM p hp)))
    canonical := by rw [← args.point] at canonical; exact canonical
    alignedPC := k.alignedPC
    validCode := k.validCode
    loaded := k.loaded
    affineConstants := k.affineConstants
    signLiteralValid := k.signLiteralValid
    signLiteralAligned := k.signLiteralAligned
    signModulus := k.signModulus
    signInverse := k.signInverse
  }

#print axioms compressionCaller
end Crypto.Kzg.ComputeKzgProof.ARM64
