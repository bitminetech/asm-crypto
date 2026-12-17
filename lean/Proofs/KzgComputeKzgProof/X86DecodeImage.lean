import Proofs.KzgComputeKzgProof.X86Invocation
import Proofs.KzgFrFromBytes.X86Equal
import Proofs.KzgFrToBytes.ARMCall

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace Crypto.Kzg.FrFromBytes.X86_64
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta read8_of_cell)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulus)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.FrFromDigest (radixSquared digestAt digestValue)
open Crypto.Kzg.FrFromDigest.X86_64 (stack wideStack nestedEntry locals wrapperWrites nestedScratch framed framed_reg framed_stack)

/-- Only immutable loader data, independent of the caller's writable buffers. -/
structure PointProofImage (rom : Crypto.Baseline.Region → Prop) (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  constantsROM : rom (constantsRegion base)
  codeROM : rom (codeRegion base)
  calleeROM : rom (multiplyCodeRegion base)
  radixROM : rom (radixRegion base)
  code : Crypto.X86_64.FieldReplay.loaded x86Instructions base cpu
  multiplyImage : Crypto.Kzg.FrMul.X86_64.loaded (multiplyBase base) cpu
  radixAlign : (radixRegion base).base.toNat % 8 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  codeRights : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  calleeRights : ∀ p, (multiplyCodeRegion base).Contains p → canonical p = true ∧ authority.executable p
  radixImage : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  modulusImage : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu (multiplyBase base)) = modulus
  inverseImage : Crypto.Kzg.FrMul.X86_64.constantWord cpu (multiplyBase base) 32 = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

end Crypto.Kzg.FrFromBytes.X86_64

namespace Crypto.Kzg.ComputeKzgProof.X86_64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice_inside regionSlice_valid)
open X86 (Cpu Val)

structure DecodeArgs (base : Val) (s u : Cpu) (n : Nat) : Prop where
  pc : u.rip = decodeBase base
  input : u.regs.get .rdi = (buffers s n).encoded.base
  output : u.regs.get .rsi = (buffers s n).scalar.base

variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u : Cpu} {n : Nat} {c : Invocation rom profile base s n}

def DecodeLoaded (c : Invocation rom profile base s n) : Prop :=
  ∀ u, SameImage rom profile base s u → u.rip = decodeBase base →
    Crypto.Kzg.FrFromBytes.X86_64.PointProofImage rom (decodeBase base) c.authority u

variable (h : AtCall c u) (a : DecodeArgs base s u n)

include a in
theorem decode_regions :
    Crypto.Kzg.FrFromBytes.X86_64.inputRegion u = (buffers s n).encoded ∧ Crypto.Kzg.FrFromBytes.X86_64.outputRegion u = (buffers s n).scalar := by
  unfold Crypto.Kzg.FrFromBytes.X86_64.inputRegion Crypto.Kzg.FrFromBytes.X86_64.outputRegion
  rw [a.input,a.output]
  exact ⟨rfl,rfl⟩

include h in
theorem decode_inside : ∀ p, (Crypto.Kzg.FrFromBytes.X86_64.ownedStack u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.regs.get .rsp) 136).Contains p → _
  rw [h.stack]
  exact stack_child (used := 64) c.enough (by decide)

include h in
theorem decode_separate : (Crypto.Kzg.FrFromBytes.X86_64.ownedStack u).Disjoint (localFrame s) := by
  change (stackRegion (u.regs.get .rsp) 136).Disjoint _
  rw [h.stack]
  exact stack_separate (used := 64) c.enough (by decide)

include h in
theorem decode_wide :
    (Crypto.Kzg.FrFromDigest.X86_64.wideStack u).Valid ∧ ∀ p, (Crypto.Kzg.FrFromDigest.X86_64.wideStack u).Contains p → (frame s).Contains p := by
  have eq : Crypto.Kzg.FrFromDigest.X86_64.wideStack u = stackRegion (s.regs.get .rsp - 56#64) 144 := by
    change (⟨u.regs.get .rsp - 136#64,144⟩ : Region) = _
    rw [h.stack,localStack,BitVec.sub_sub]
    simp only [stackRegion,BitVec.sub_sub]
    rfl
  rw [eq]
  refine ⟨stackRegion_valid _ _ ?_,stack_child (used := 56) c.enough (by decide)⟩
  have := c.enough
  rw [BitVec.toNat_sub_of_le (by change 56 ≤ (s.regs.get .rsp).toNat;omega)]
  change 144 ≤ (s.regs.get .rsp).toNat - 56
  omega

end Crypto.Kzg.ComputeKzgProof.X86_64
