import Proofs.BlsG2Neg.Layout
import Proofs.BlsG2Neg.RISCV64PrefixReplay
import Proofs.BlsFp2NegStandard.RISCVEqual
import Proofs.Poly1305.RISCV64SailSchedule

namespace Crypto.BlsG2Neg.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open LeanRV64D

inductive Image
  | wrapper | callee | coefficient

def Image.address (base : Addr) : Image → Addr
  | .wrapper => base
  | .callee => calleeBase base
  | .coefficient => calleeBase base + BitVec.ofInt 64 Crypto.BlsFp2NegStandard.riscvReferenceDelta

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .callee => Crypto.BlsFp2NegStandard.riscvInstructions
  | .coefficient => Crypto.BlsFpNeg.StandardImage.riscvInstructions

def frameRegion (s : CPU) : Region := ⟨s.reg 2#5 - 224#64, 224⟩
def ownFrame (s : CPU) : Region := ⟨s.reg 2#5 - 112#64, 112⟩
def imageRegion (base : Addr) (image : Image) : Region :=
  ⟨image.address base, byteLength image.bytes + 2⟩

def poolRegion (base : Addr) : Region :=
  ⟨Image.address base .coefficient + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.riscvModulusOffset, 48⟩

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ image, (imageRegion base image).Contains p) ∨ (poolRegion base).Contains p ∨
    ((pointRegion (source s)).Contains p ∧ ¬(pointRegion (destination s)).Contains p)
  exclusive p := (pointRegion (destination s)).Contains p ∨ (frameRegion s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  nativeImage : ∀ image : Image, loaded image.bytes (image.address base) cpu
  baseAligned : base.toNat % 8 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackRoom : 224 ≤ (cpu.reg 2#5).toNat
  inputAligned : (source cpu).toNat % 8 = 0
  outputAligned : (destination cpu).toNat % 8 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  inputExtent : (pointRegion (source cpu)).Valid
  outputExtent : (pointRegion (destination cpu)).Valid
  frameExtent : (frameRegion cpu).Valid
  imageExtent : ∀ image, (imageRegion base image).Valid
  poolExtent : (poolRegion base).Valid
  point : Valid (pointAt cpu.mem (source cpu))
  pool : Crypto.BlsFpNeg.RISCV64.Standard.memoryWords cpu (poolRegion base).base = Crypto.BlsFpNeg.modulusWords
  pointsDisjoint : (pointRegion (source cpu)).Disjoint (pointRegion (destination cpu))
  frameSource : (frameRegion cpu).Disjoint (pointRegion (source cpu))
  frameDestination : (frameRegion cpu).Disjoint (pointRegion (destination cpu))
  separation : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  nativeExecutable : ∀ image : Image, cpu.mem.canExec (image.address base) (byteLength image.bytes + 2) = true
  readable : ∀ p, (pointRegion (source cpu)).Contains p ∨ (frameRegion cpu).Contains p ∨ (poolRegion base).Contains p →
    cpu.mem.canRead p 1 = true
  writable : ∀ p, (scope base cpu).exclusive p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (scope base cpu) cpu.mem

theorem Invocation.sameOrDisjoint {base} (c : Invocation base) :
    source c.cpu = destination c.cpu ∨ (pointRegion (source c.cpu)).Disjoint (pointRegion (destination c.cpu)) :=
  Or.inr c.pointsDisjoint

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  entry : StateAgrees machine c.cpu
  placement : ∀ image : Image, ChunkCodePlacement image.bytes (image.address base) c.cpu.mem
  executable : ∀ (image : Image) tick s, s.mem.canExec (image.address base) (byteLength image.bytes + 2) = true →
    (schedule.advance tick s).canExec (image.address base) (byteLength image.bytes + 2) = true
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

theorem Invocation.code_grants {base : Addr} (c : Invocation base) :
    CodeGrants riscvInstructions base c.cpu := by
  refine ⟨?_, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  · have aligned := c.baseAligned
    omega
  · exact fun j hj => (allPerm_true_iff _ _ _ _).mp (c.nativeExecutable .wrapper) j (by change _ < byteLength riscvInstructions + 2; omega)

theorem Invocation.image_held {base : Addr} (c : Invocation base) (image : Image) (i : Nat)
    (hi : i < byteLength image.bytes + 2) : (scope base c.cpu).protected (image.address base + BitVec.ofNat 64 i) :=
  .inl (.inl ⟨image, caller_region_contains_offset _ (c.imageExtent image) _ hi⟩)

private theorem toNat_sub_of_room (cap : Nat) (v : Addr) (enough : cap ≤ v.toNat) :
    (v - BitVec.ofNat 64 cap).toNat = v.toNat - cap := by
  have limit := v.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]
  omega

theorem Invocation.outerFrameAddress {base : Addr} (c : Invocation base) :
    (ownFrame c.cpu).base.toNat = (c.cpu.reg 2#5).toNat - 112 :=
  toNat_sub_of_room 112 _ (by have := c.stackRoom; omega)

theorem Invocation.frameAddress {base : Addr} (c : Invocation base) :
    (frameRegion c.cpu).base.toNat = (c.cpu.reg 2#5).toNat - 224 :=
  toNat_sub_of_room 224 _ c.stackRoom

theorem Invocation.ownFrameValid {base : Addr} (c : Invocation base) : (ownFrame c.cpu).Valid := by
  change (ownFrame c.cpu).base.toNat + 112 ≤ 2 ^ 64
  rw [c.outerFrameAddress]
  have := (c.cpu.reg 2#5).isLt
  omega

theorem Invocation.ownFrameInside {base : Addr} (c : Invocation base) {p : Addr}
    (inside : (ownFrame c.cpu).Contains p) : (frameRegion c.cpu).Contains p := by
  change (ownFrame c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (ownFrame c.cpu).base.toNat + 112 at inside
  change (frameRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (frameRegion c.cpu).base.toNat + 224
  rw [c.outerFrameAddress] at inside
  rw [c.frameAddress]
  omega

end Crypto.BlsG2Neg.RISCV64
