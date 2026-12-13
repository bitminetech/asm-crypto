import Proofs.BlsFp6MulVStandard.X86Linked
import Proofs.BlsFp6MulVStandard.X86Grants

namespace Crypto.BlsFp6MulVStandard.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp6Neg (fullRegion)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.P256.ModAdd.X86_64 (loaded)
open Crypto.BlsFp2MulNrStandard.X86_64 (ImageId wrapperRegion scalarRegion wrapper_code_size)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Mul.X86_64 (Subset)

def codeRegion (sha : Bool) (s : Cpu) (id : SegmentId) : Region :=
  ⟨(family sha s.rip).address id, Crypto.Keccak256.byteLength ((family sha s.rip).bytes id)⟩

def scope (sha : Bool) (s : Cpu) : BorrowScope where
  shared p := (∃ id, (codeRegion sha s id).Contains p) ∨ (∃ hi, (modulusPool sha s hi).Contains p) ∨
    (fullRegion (input s)).Contains p ∨ (outerLink s).Contains p
  exclusive p := (stack s).Contains p ∨ (fullRegion (output s)).Contains p

structure Call (sha : Bool) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  boundary : Boundary cpu
  childInputs : AuthorityInputs sha cpu authority
  loadedWrapper : loaded (wrapperBytes sha) cpu.rip cpu
  extent : ∀ id, (codeRegion sha cpu id).Valid
  target : canonical (callee sha cpu.rip) = true
  stackCode : ∀ id, (stack cpu).Disjoint (codeRegion sha cpu id)
  outCode : ∀ id, (fullRegion (output cpu)).Disjoint (codeRegion sha cpu id)
  outPool : ∀ hi, (fullRegion (output cpu)).Disjoint (modulusPool sha cpu hi)
  executable : ∀ id q, (codeRegion sha cpu id).Contains q → canonical q = true ∧ authority.executable q
  outWrite : ∀ q, (fullRegion (output cpu)).Contains q → canonical q = true ∧ authority.writable q
  link : ∀ q, (outerLink cpu).Contains q → canonical q = true ∧ authority.readable q

def clipped {sha : Bool} {base : Val} (c : Call sha base) : Authority :=
  ⟨fun q => c.authority.readable q ∧ (scope sha c.cpu).protected q,
    fun q => c.authority.writable q ∧ (scope sha c.cpu).exclusive q,
    fun q => c.authority.executable q ∧ ∃ id, (codeRegion sha c.cpu id).Contains q⟩

theorem clipped_scoped {sha : Bool} {base : Val} (c : Call sha base) :
    ScopedAuthority (scope sha c.cpu) (clipped c) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩

theorem clipped_subset {sha : Bool} {base : Val} (c : Call sha base) : Subset (clipped c) c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

theorem code_held {sha : Bool} {base : Val} (c : Call sha base) (id : SegmentId)
    (j : Nat) (fits : j < Crypto.Keccak256.byteLength ((family sha c.cpu.rip).bytes id)) :
    (scope sha c.cpu).protected ((family sha c.cpu.rip).address id + BitVec.ofNat 64 j) :=
  .inl (.inl ⟨id, caller_region_contains_offset _ (c.extent id) j fits⟩)

theorem wrapper_authority {sha : Bool} {base : Val} (c : Call sha base) :
    CodeAuthority (wrapperBytes sha) c.cpu.rip (clipped c) := by
  constructor
  · intro j fits
    have here := caller_region_contains_offset _ (c.extent .wrapper) j fits
    exact ⟨(c.executable .wrapper _ here).1, (c.executable .wrapper _ here).2, ⟨.wrapper, here⟩⟩
  · intro p h w
    obtain ⟨id, code⟩ := h.2
    rcases w.2 with frame | out
    · exact c.stackCode id p ⟨frame, code⟩
    · exact c.outCode id p ⟨out, code⟩

private theorem wrapper_region (sha : Bool) (s : Cpu) :
    codeRegion sha s (.child .wrapper) = wrapperRegion (callee sha s.rip) := by
  unfold codeRegion wrapperRegion
  change Region.mk (callee sha s.rip) (Crypto.Keccak256.byteLength
    (Crypto.BlsFp2MulNrStandard.X86_64.bytes sha)) = _
  rw [wrapper_code_size]

private theorem scalar_region (sha : Bool) (s : Cpu) (hi : Bool) :
    codeRegion sha s (.child (if hi then .add else .sub)) = scalarRegion sha (callee sha s.rip) hi := by
  have n : (codeRegion sha s (.child (if hi then .add else .sub))).bytes =
      (scalarRegion sha (callee sha s.rip) hi).bytes := by
    cases sha <;> cases hi
    · change Crypto.Keccak256.byteLength (Crypto.BlsFp2MulNrStandard.X86_64.imageBytes false .sub) = 195; decide +kernel
    · change Crypto.Keccak256.byteLength (Crypto.BlsFp2MulNrStandard.X86_64.imageBytes false .add) = 185; decide +kernel
    · change Crypto.Keccak256.byteLength (Crypto.BlsFp2MulNrStandard.X86_64.imageBytes true .sub) = 195; decide +kernel
    · change Crypto.Keccak256.byteLength (Crypto.BlsFp2MulNrStandard.X86_64.imageBytes true .add) = 185; decide +kernel
  cases hi <;> exact congrArg (fun size => Region.mk _ size) n

def limited_child {sha : Bool} {base : Val} (c : Call sha base) : AuthorityInputs sha c.cpu (clipped c) :=
  { c.childInputs with
    readInput := fun q h => ⟨(c.childInputs.readInput q h).1, (c.childInputs.readInput q h).2, .inl (.inr (.inr (.inl h)))⟩
    readPool := fun hi q h => ⟨(c.childInputs.readPool hi q h).1, (c.childInputs.readPool hi q h).2, .inl (.inr (.inl ⟨hi,h⟩))⟩
    execChild := fun q h => ⟨(c.childInputs.execChild q h).1, (c.childInputs.execChild q h).2,
      ⟨.child .wrapper, wrapper_region sha c.cpu ▸ h⟩⟩
    execScalar := fun hi q h => ⟨(c.childInputs.execScalar hi q h).1, (c.childInputs.execScalar hi q h).2,
      ⟨.child (if hi then .add else .sub), scalar_region sha c.cpu hi ▸ h⟩⟩
    readStack := fun q h => ⟨(c.childInputs.readStack q h).1, (c.childInputs.readStack q h).2, .inr (.inl h)⟩
    writeStack := fun q h => ⟨(c.childInputs.writeStack q h).1, (c.childInputs.writeStack q h).2, .inl h⟩ }

def grants {sha : Bool} {base : Val} (c : Call sha base) : Grants c.cpu (clipped c) :=
  ⟨(limited_child c).readInput, fun q h => ⟨(c.outWrite q h).1, (c.outWrite q h).2, .inr h⟩,
    (limited_child c).readStack, (limited_child c).writeStack,
    fun q h => ⟨(c.link q h).1, (c.link q h).2, .inl (.inr (.inr (.inr h)))⟩⟩

end Crypto.BlsFp6MulVStandard.X86_64
