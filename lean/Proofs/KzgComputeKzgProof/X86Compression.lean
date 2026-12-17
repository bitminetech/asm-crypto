import Proofs.KzgComputeKzgProof.X86Invocation
import Proofs.BlsG1Compress.X86Invocation
import Proofs.BlsSkToPk.X86Compress

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000
namespace Crypto.BlsG1Compress.X86_64

local instance CommitmentBaselineProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨false⟩
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.X86_64 (readLimbs)

structure CommitmentImage (rom : Region → Prop) (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  codeROM : ∀ p, imageMember base cpu p → ∃ r, rom r ∧ r.Contains p
  dataROM : ∀ p, constantsMember base cpu p → ∃ r, rom r ∧ r.Contains p
  validCode : ∀ i, (imageRegion base cpu i).Valid
  loaded : ∀ i : Image, loaded i.bytes (i.address base (affineEntry cpu)) cpu
  codeRights : ∀ i : Image, CodeAuthority i.bytes (i.address base (affineEntry cpu)) authority
  childCanonical : ∀ child : Callee, canonical (child.base base) = true
  affineConstants : AffineConstants base cpu
  signValid : (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion (Callee.signBit.base base)).Valid
  signAligned : (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion (Callee.signBit.base base)).base.toNat % 8 = 0
  signModulus : readLimbs cpu.mem (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion (Callee.signBit.base base)).base = Crypto.BlsFpNeg.modulusWords

end Crypto.BlsG1Compress.X86_64

namespace Crypto.Kzg.ComputeKzgProof.X86_64
open Crypto.Baseline (Address Region Authority)
open Crypto.HMACSHA256 (stackRegion)
open X86
local instance commitmentProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨false⟩

structure CompressArgs (base : Val) (s u : Cpu) (n : Nat) : Prop where
  pc : u.rip = compressBase base
  point : u.regs.get .rdi = (buffers s n).point.base
  output : u.regs.get .rsi = (buffers s n).dest

variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u : Cpu} {n : Nat}
    {c : Invocation rom profile base s n}

def CompressionLoaded (c : Invocation rom profile base s n) : Prop :=
  ∀ u, SameImage rom profile base s u → u.rip = compressBase base →
    Crypto.BlsG1Compress.X86_64.CommitmentImage rom (compressBase base) u c.authority

variable (h : AtCall c u) (args : CompressArgs base s u n)
include h in
theorem compress_inside :
    ∀ p, (Crypto.BlsG1Compress.X86_64.frame u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.regs.get .rsp) 1384).Contains p → _
  rw [h.stack]
  exact stack_child (used := 64) h.parent.enough (by decide)

include h in
theorem compress_separate :
    (Crypto.BlsG1Compress.X86_64.frame u).Disjoint (localFrame s) := by
  change (stackRegion (u.regs.get .rsp) 1384).Disjoint _
  rw [h.stack]
  exact stack_separate (used := 64) h.parent.enough (by decide)

include args in
theorem compress_regions :
    Crypto.BlsG1Compress.X86_64.input u = (buffers s n).point ∧
    Crypto.BlsG1Compress.X86_64.output u = (buffers s n).output := by
  unfold Crypto.BlsG1Compress.X86_64.input Crypto.BlsG1Compress.X86_64.output
  rw [args.point,args.output]
  exact ⟨rfl,rfl⟩

def compressionCaller (h : AtCall c u) (args : CompressArgs base s u n) (image : CompressionLoaded c)

    (canonical : Crypto.BlsG1Neg.Valid (Crypto.BlsG1Double.readPoint (Crypto.X86_64.byteView u.mem) (buffers s n).point.base)) :
    Crypto.BlsG1Compress.X86_64.Caller (compressBase base) := by
  have k := image u h.fixed args.pc
  have a := compress_regions args
  have inside := compress_inside h
  have valid := h.ready
  have rom_shared (p : Address) (z : ∃ r, rom r ∧ r.Contains p) : (scope rom profile base s n).shared p := by
    obtain ⟨r,hr,hp⟩ := z
    exact .inr (.inr (.inr ⟨r,(.inr (.inr (.inl hr))),hp⟩))
  have no_write (p : Address) (x : (Crypto.BlsG1Compress.X86_64.scope (compressBase base) u).exclusive p)
      (z : ∃ r, rom r ∧ r.Contains p) : False := by
    apply c.mapping.apart p (rom_shared p z)
    rcases x with out | st
    · rw [a.2] at out
      exact .inr (.inr (.inl out))
    · exact .inl (inside p st)
  have disjoint : (Crypto.BlsG1Compress.X86_64.input u).Disjoint (Crypto.BlsG1Compress.X86_64.output u) := by
    rw [a.1,a.2]
    exact fun p hp => valid.outputScratch p ⟨hp.2,valid.point_inside p hp.1⟩
  have si : (Crypto.BlsG1Compress.X86_64.frame u).Disjoint (Crypto.BlsG1Compress.X86_64.input u) := by
    rw [a.1]
    exact fun p hp => c.mapping.stackStorage p ⟨inside p hp.1,valid.point_inside p hp.2⟩
  have so : (Crypto.BlsG1Compress.X86_64.frame u).Disjoint (Crypto.BlsG1Compress.X86_64.output u) := by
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

    authority := c.authority
    stackAlign := h.align
    validReturn := h.incoming_valid
    returnCanonical := h.link
    inputOutput := disjoint
    stackInput := si
    stackOutput := so
    returnOutput := by
      rw [a.2]
      exact fun p hp => c.mapping.stackOutput p ⟨h.parent.link_inside h.stack p hp.1,hp.2⟩
    readReturn := fun p hp => c.readable p (.inr (.inl (h.parent.link_inside h.stack p hp)))

    stackAvailable := Nat.le_trans (by decide) h.room
    noCodeWrite := fun p x y => no_write p x (k.codeROM p y)
    noConstantWrite := fun p x y => no_write p x (k.dataROM p y)
    readInput := by rw [a.1];exact fun p hp => c.readable p (.inr (.inr (.inl (valid.point_inside p hp))))
    readOutput := by rw [a.2];exact fun p hp => c.readable p (.inr (.inr (.inr (.inl hp))))
    writeOutput := by rw [a.2];exact fun p hp => c.writable p (.inr (.inr (.inl hp)))
    readFrame := fun p hp => c.readable p (.inr (.inl (inside p hp)))
    writeFrame := fun p hp => c.writable p (.inl (inside p hp))
    readConstants := fun p hp => c.readable p (.inl (rom_shared p (k.dataROM p hp)))
    canonical := by rw [Crypto.BlsSkToPk.X86_64.point_read,args.point];exact canonical
    validCode := k.validCode
    loaded := k.loaded
    codeRights := k.codeRights
    childCanonical := k.childCanonical
    affineConstants := k.affineConstants
    signValid := k.signValid
    signAligned := k.signAligned
    signModulus := k.signModulus
  }

#print axioms compressionCaller
end Crypto.Kzg.ComputeKzgProof.X86_64
