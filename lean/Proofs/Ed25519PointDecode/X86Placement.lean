import Proofs.Ed25519PointDecode.X86Dispatch
import Proofs.Ed25519PointEncode.ARM64FieldArguments

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Add (fieldRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices alignedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

inductive Routine where
  | decode | mul | add | sub | pow | freeze
  deriving DecidableEq

def Routine.offset : Routine → Nat
  | .decode => 0
  | .mul => mulOffset
  | .add => addOffset
  | .sub => subOffset
  | .pow => powOffset
  | .freeze => freezeOffset

def Routine.image : Routine → List (Array UInt8)
  | .decode => instructions
  | .mul => Crypto.Ed25519.FeMul.X86_64.instructions
  | .add => Crypto.Ed25519.Add.X86_64.instructions
  | .sub => Crypto.Ed25519.Sub.X86_64.instructions
  | .pow => Crypto.Ed25519.FePow.X86_64.instructions
  | .freeze => Crypto.Ed25519.Freeze.x86Instructions

def Routine.address (r : Routine) (base : Val) : Val := base + BitVec.ofNat 64 r.offset

def linkedArea (base : Val) : Region := ⟨base, 2352⟩
def Routine.area (r : Routine) (base : Val) : Region := ⟨r.address base, byteLength r.image⟩

set_option maxRecDepth 16000

private theorem routineExtent (r : Routine) : r.offset + byteLength r.image ≤ 2352 := by
  cases r <;> decide +kernel

theorem Routine.valid {base : Val} (r : Routine) (valid : (linkedArea base).Valid) : (r.area base).Valid :=
  slice_valid valid (routineExtent r) (by cases r <;> decide)

theorem Routine.inside {base : Val} (r : Routine) (valid : (linkedArea base).Valid) (p : Val)
    (found : (r.area base).Contains p) : (linkedArea base).Contains p :=
  slice_inside valid (routineExtent r) (by cases r <;> decide) p found

def storage (s : Cpu) : Region := ⟨s.regs.get .rsp - 648#64, 648⟩
def callerInput (s : Cpu) : Region := fieldRegion (s.regs.get .rdi)
def callerOutput (s : Cpu) : Region := ⟨s.regs.get .rsi, 128⟩
def callerLink (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def frameBase (s : Cpu) : Val := s.regs.get .rsp - 408#64
def localArea (s : Cpu) : Region := ⟨frameBase s, 352⟩
def workArea (s : Cpu) : Region := ⟨(storage s).base, 592⟩

def Borrowed (base : Val) (s : Cpu) : BorrowScope where
  shared p := (linkedArea base).Contains p ∨ (callerInput s).Contains p ∨ (callerLink s).Contains p
  exclusive p := (storage s).Contains p ∨ (callerOutput s).Contains p

def textFootprint (base p : Val) : Prop := ∃ r : Routine, (r.area base).Contains p

structure Caller (base : Val) where
  cpu : Cpu
  auth : Authority
  live : cpu.ms = none
  entry : cpu.rip = base
  image : ∀ r : Routine, loaded r.image (r.address base) cpu
  execute : ∀ r : Routine, ∀ j < byteLength r.image, auth.executable (r.address base + BitVec.ofNat 64 j)
  linkedValid : (linkedArea base).Valid
  stackFits : 648 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputValid : (callerInput cpu).Valid
  inputAligned : (callerInput cpu).base.toNat % 8 = 0
  outputValid : (callerOutput cpu).Valid
  outputAligned : (callerOutput cpu).base.toNat % 8 = 0
  linkValid : (callerLink cpu).Valid
  linkCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  address : ∀ p, (Borrowed base cpu).protected p → canonical p = true
  stackSeparate : ∀ p, (storage cpu).Contains p → ¬(Borrowed base cpu).shared p
  outputSeparate : ∀ p, (callerOutput cpu).Contains p → ¬(Borrowed base cpu).shared p
  stackOutput : (storage cpu).Disjoint (callerOutput cpu)
  inputRead : ∀ p, (callerInput cpu).Contains p → auth.readable p
  returnRead : ∀ p, (callerLink cpu).Contains p → auth.readable p
  literalRead : ∀ off ∈ [coefficientOffset, exponentOffset, sqrtMinusOneOffset], ∀ p,
    (fieldRegion (base + BitVec.ofNat 64 off)).Contains p → auth.readable p
  stackRead : ∀ p, (storage cpu).Contains p → auth.readable p
  stackWrite : ∀ p, (storage cpu).Contains p → auth.writable p
  outputWrite : ∀ p, (callerOutput cpu).Contains p → auth.writable p
  baseAligned : base.toNat % 8 = 0

def Caller.clipped {base : Val} (c : Caller base) : Authority :=
  ⟨fun p => c.auth.readable p ∧ (Borrowed base c.cpu).protected p,
    fun p => c.auth.writable p ∧ (Borrowed base c.cpu).exclusive p,
    fun p => c.auth.executable p ∧ textFootprint base p⟩

theorem Caller.permissions {base : Val} (c : Caller base) : ScopedAuthority (Borrowed base c.cpu) c.clipped :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h =>
    h.2.elim (fun r inCode => .inl (.inl (r.inside c.linkedValid _ inCode)))⟩

theorem Caller.text {base : Val} (c : Caller base) (r : Routine) :
    CodeAuthority r.image (r.address base) c.clipped := by
  refine ⟨?_, ?_⟩
  · intro j fit
    have member := caller_region_contains_offset _ (r.valid c.linkedValid) j fit
    exact ⟨c.address _ (.inl (.inl (r.inside c.linkedValid _ member))), c.execute r j fit, r, member⟩
  · intro p executable writable
    have shared : (Borrowed base c.cpu).shared p :=
      executable.2.elim (fun r found => .inl (r.inside c.linkedValid p found))
    exact writable.2.elim (fun h => c.stackSeparate p h shared) (fun h => c.outputSeparate p h shared)

theorem Caller.storageValid {base : Val} (c : Caller base) : (storage c.cpu).Valid := by
  have fits : 648#64 ≤ c.cpu.regs.get .rsp := c.stackFits
  change (c.cpu.regs.get .rsp - 648#64).toNat + 648 ≤ 2^64
  rw [BitVec.toNat_sub_of_le fits]
  have hi := (c.cpu.regs.get .rsp).isLt
  change 648 ≤ (c.cpu.regs.get .rsp).toNat at fits
  change (c.cpu.regs.get .rsp).toNat - 648 + 648 ≤ 2^64
  omega

theorem frameBase_eq (s : Cpu) : frameBase s = (storage s).base + 240#64 := by
  unfold frameBase storage
  simp only
  bv_omega

theorem Caller.storageByte {base : Val} (c : Caller base) {j : Nat} (fit : j < 648) :
    (storage c.cpu).Contains ((storage c.cpu).base + BitVec.ofNat 64 j) :=
  caller_region_contains_offset _ c.storageValid j fit

theorem Caller.stackReadable {base : Val} (c : Caller base) {p : Val} (h : (storage c.cpu).Contains p) :
    canonical p = true ∧ c.clipped.readable p := ⟨c.address _ (.inr (.inl h)), c.stackRead _ h, .inr (.inl h)⟩

theorem Caller.stackWritable {base : Val} (c : Caller base) {p : Val} (h : (storage c.cpu).Contains p) :
    canonical p = true ∧ c.clipped.writable p := ⟨c.address _ (.inr (.inl h)), c.stackWrite _ h, .inl h⟩

theorem Caller.outputWritable {base : Val} (c : Caller base) {p : Val} (h : (callerOutput c.cpu).Contains p) :
    canonical p = true ∧ c.clipped.writable p := ⟨c.address _ (.inr (.inr h)), c.outputWrite _ h, .inr h⟩

end Crypto.Ed25519.PointDecode.X86_64
