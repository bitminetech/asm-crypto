import Proofs.KzgComputeKzgProof.X86Invocation
import Proofs.KzgFrToBytes.X86Equal
import Proofs.KzgFrToBytes.ARMCall

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace Crypto.Kzg.FrToBytes.X86_64
open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.FrCanonical.X86_64 (stack locals nestedEntry)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulus)

/-- Only immutable loader data, independent of the caller's writable buffers. -/
structure PointProofImage (rom : Crypto.Baseline.Region → Prop) (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  constantsROM : rom (constantsRegion base)
  imagesROM : ∀ i, rom (imageRegion base i)
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  constantAlign : (constantsRegion base).base.toNat % 8 = 0
  imageRights : ∀ r p, (imageRegion base r).Contains p → canonical p = true ∧ authority.executable p
  modulusImage : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu
    (Crypto.Kzg.FrCanonical.X86_64.multiplyBase (canonicalBase base))) = modulus
  inverseImage : Crypto.Kzg.FrMul.X86_64.constantWord cpu (Crypto.Kzg.FrCanonical.X86_64.multiplyBase (canonicalBase base)) 32 =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

end Crypto.Kzg.FrToBytes.X86_64

namespace Crypto.Kzg.ComputeKzgProof.X86_64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice_inside regionSlice_valid)
open X86 (Cpu Val)

structure EncodeArgs (base : Val) (s u : Cpu) (n : Nat) : Prop where
  pc : u.rip = encodeBase base
  input : u.regs.get .rdi = (buffers s n).value.base
  output : u.regs.get .rsi = (buffers s n).answer.base

variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u : Cpu} {n : Nat} {c : Invocation rom profile base s n}

def EncodeLoaded (c : Invocation rom profile base s n) : Prop :=
  ∀ u, SameImage rom profile base s u → u.rip = encodeBase base →
    Crypto.Kzg.FrToBytes.X86_64.PointProofImage rom (encodeBase base) c.authority u

variable (h : AtCall c u) (a : EncodeArgs base s u n)

include a in
theorem encode_regions :
    Crypto.Kzg.FrToBytes.X86_64.inputRegion u = (buffers s n).value ∧ Crypto.Kzg.FrToBytes.X86_64.outputRegion u = (buffers s n).answer := by
  unfold Crypto.Kzg.FrToBytes.X86_64.inputRegion Crypto.Kzg.FrToBytes.X86_64.outputRegion
  rw [a.input,a.output]
  exact ⟨rfl,rfl⟩

include h in
theorem encode_inside : ∀ p, (Crypto.Kzg.FrToBytes.X86_64.ownedStack u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.regs.get .rsp) 232).Contains p → _
  rw [h.stack]
  exact stack_child (used := 64) c.enough (by decide)

include h in
theorem encode_separate : (Crypto.Kzg.FrToBytes.X86_64.ownedStack u).Disjoint (localFrame s) := by
  change (stackRegion (u.regs.get .rsp) 232).Disjoint _
  rw [h.stack]
  exact stack_separate (used := 64) c.enough (by decide)

include h in
theorem encode_wide :
    (Crypto.Kzg.FrToBytes.X86_64.wideStack u).Valid ∧ ∀ p, (Crypto.Kzg.FrToBytes.X86_64.wideStack u).Contains p → (frame s).Contains p := by
  have eq : Crypto.Kzg.FrToBytes.X86_64.wideStack u = stackRegion (s.regs.get .rsp - 56#64) 240 := by
    change (⟨u.regs.get .rsp - 232#64,240⟩ : Region) = _
    rw [h.stack,localStack,BitVec.sub_sub]
    simp only [stackRegion,BitVec.sub_sub]
    rfl
  rw [eq]
  refine ⟨stackRegion_valid _ _ ?_,stack_child (used := 56) c.enough (by decide)⟩
  have := c.enough
  rw [BitVec.toNat_sub_of_le (by change 56 ≤ (s.regs.get .rsp).toNat;omega)]
  change 240 ≤ (s.regs.get .rsp).toNat - 56
  omega

end Crypto.Kzg.ComputeKzgProof.X86_64
