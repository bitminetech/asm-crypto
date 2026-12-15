import Proofs.BlsSkToPk.X86Multiply

namespace Crypto.BlsG1Compress.X86_64
local instance SkInvocationBaselineProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨false⟩
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.X86_64 (readLimbs)
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

open Crypto.Poly1305.X86_64 (execute_append)
theorem sk_affine {base : Val} {s : Cpu} (pc : s.rip = base) (live : s.ms = none)
    (target : canonical (Callee.affine.base base) = true) :
    (affineEntry s).rip = Callee.affine.base base := by
  have cap := capture_effect s live
  have fold := scan_effect (captured s) cap.live
  have flag := mark_effect (scanned (captured s)) fold.live
  have exactHead : headEnd s = marked (scanned (captured s)) := by
    simp [headEnd, head, execute_append, captured, scanned, marked]
  apply (enter_effect .affine base (headEnd s) ?_ ?_ target).pc
  · rw [exactHead,flag.pc,fold.pc,cap.pc,pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · rw [exactHead];exact flag.live

def skIndex (base : Val) (s : Cpu) : Cpu := {s with rip := base, ms := none}

theorem sk_address {base : Val} {s t : Cpu} (same : (affineEntry t).rip = (affineEntry s).rip)
    (i : Image) : i.address base (affineEntry t) = i.address base (affineEntry s) := by
  cases i <;> simp only [Image.address,Crypto.BlsG1Affine.X86_64.fieldFamily,
    Crypto.BlsG1Affine.X86_64.inverseBase,same]

theorem sk_constants {base : Val} {s t : Cpu} (same : (affineEntry t).rip = (affineEntry s).rip)
    (p : Val) : constantsMember base t p = constantsMember base s p := by
  simp only [constantsMember,Crypto.BlsG1Affine.X86_64.constants,Crypto.BlsG1Affine.X86_64.inverseBase,same]

structure SkData (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  validCode : ∀ i, (imageRegion base (skIndex base cpu) i).Valid
  loaded : ∀ i : Image, loaded i.bytes (i.address base (affineEntry (skIndex base cpu))) cpu
  codeRights : ∀ i : Image, CodeAuthority i.bytes (i.address base (affineEntry (skIndex base cpu))) authority
  childCanonical : ∀ child : Callee, canonical (child.base base) = true
  readConstants : ∀ p, constantsMember base (skIndex base cpu) p → canonical p = true ∧ authority.readable p
  affineConstants : AffineConstants base cpu
  signValid : (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion (Callee.signBit.base base)).Valid
  signAligned : (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion (Callee.signBit.base base)).base.toNat % 8 = 0
  signModulus : readLimbs cpu.mem (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion (Callee.signBit.base base)).base = Crypto.BlsFpNeg.modulusWords

end Crypto.BlsG1Compress.X86_64
