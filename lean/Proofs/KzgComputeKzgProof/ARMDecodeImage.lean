import Proofs.KzgComputeKzgProof.ARMInvocation
import Proofs.KzgFrFromBytes.ARMEqual
import Proofs.KzgFrToBytes.ARMCall

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace Crypto.Kzg.FrFromBytes.ARM64
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrFromDigest (radixSquared digestAt)
open Crypto.Kzg.FrFromDigest.ARM64 (locals)

/-- Only immutable loader data, independent of the caller's writable buffers. -/
structure PointProofImage (rom : Crypto.Baseline.Region → Prop) (base : Word) (cpu : State) : Prop where
  codeROM : rom (codeRegion base)
  multiplyROM : rom (multiplyRegion base)
  constantsROM : rom (constantsRegion base)
  radixROM : rom (radixRegion base)
  image : (codeImage base).CodeLoaded cpu.mem
  multiplyImage : (Crypto.Kzg.FrMul.ARM64.program (multiplyBase base)).CodeLoaded cpu.mem
  radixAligned : (radixRegion base).base.toNat % 8 = 0
  constantAligned : (constantsRegion base).base.toNat % 8 = 0
  radixMatch : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  constantsMatch : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 negInverse

end Crypto.Kzg.FrFromBytes.ARM64

namespace Crypto.Kzg.ComputeKzgProof.ARM64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice_inside regionSlice_valid)
open Arm64 (State)

structure DecodeArgs (base : Word) (s u : State) (n : Nat) : Prop where
  pc : u.pc = decodeBase base
  input : u.readReg64 .x0 = (buffers s n).encoded.base
  output : u.readReg64 .x1 = (buffers s n).scalar.base

variable {rom : Region → Prop} {base : Word} {s u : State} {n : Nat} {c : Invocation rom base s n}

def DecodeLoaded (c : Invocation rom base s n) : Prop :=
  ∀ u, SameImage rom base s u → u.pc = decodeBase base →
    Crypto.Kzg.FrFromBytes.ARM64.PointProofImage rom (decodeBase base) u

variable (h : AtCall c u) (a : DecodeArgs base s u n)

include a in
theorem decode_regions :
    Crypto.Kzg.FrFromBytes.ARM64.inputRegion u = (buffers s n).encoded ∧ Crypto.Kzg.FrFromBytes.ARM64.outputRegion u = (buffers s n).scalar := by
  unfold Crypto.Kzg.FrFromBytes.ARM64.inputRegion Crypto.Kzg.FrFromBytes.ARM64.outputRegion
  rw [a.input,a.output]
  exact ⟨rfl,rfl⟩

include h in
theorem decode_inside : ∀ p, (Crypto.Kzg.FrFromBytes.ARM64.stackRegion u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.sp) 128).Contains p → _
  rw [h.stack]
  exact stack_child (used := 96) c.enough (by decide)

include h in
theorem decode_separate : (Crypto.Kzg.FrFromBytes.ARM64.stackRegion u).Disjoint (localFrame s) := by
  change (stackRegion (u.sp) 128).Disjoint _
  rw [h.stack]
  exact stack_separate (used := 96) c.enough (by decide)

end Crypto.Kzg.ComputeKzgProof.ARM64
