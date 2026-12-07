import Proofs.SHA512Blocks.ARM64ImagePermissions
import Proofs.SHA512Blocks.ARM64CallerHandoff
import Proofs.SHA512Block.ARM64SeedWrapperPath
import Proofs.Keccak256.LogicalMemory
import Proofs.HMACSHA256.EncodedByteList
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write caller_read_of_bytes)
open Crypto.Reference (ByteList sha512InitialWord)
open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.SHA512Block.ARM64 (seedInitProgram blockProgram)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Keccak256 (CallMemory logicalMemory logicalPermission logical_read_one logical_write_one)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

def callMemory (base : Word) (s : Arm64.State) (extent : Nat) : CallMemory where
  input := ⟨s.readReg64 .x0, extent⟩
  digest := ⟨s.readReg64 .x1, 64⟩
  frame := ⟨s.sp - 1056#64, 1056⟩
  image := ⟨base, 2352⟩

structure LinkedImage (base : Word) (m : Arm64.Memory) : Prop where
  wrapper : (Caller.wrapper base).CodeLoaded m
  init : (seedInitProgram (base + 112#64)).CodeLoaded m
  update : (Caller.update (base + 160#64)).CodeLoaded m
  final : (Caller.final (base + 464#64)).CodeLoaded m
  blocks : (blockProgram (base + 704#64)).CodeLoaded m
  initial : ∀ i : Fin 8, m.read64 (base + 2280#64 + BitVec.ofNat 64 (8 * i.val)) = sha512InitialWord i
  singleBlock : m.read64 (base + 2344#64) = 1#64
  constants : ∀ i : Fin 80, m.read64 (base + 1640#64 + BitVec.ofNat 64 (8 * i.val)) = roundConstant i

structure CallerEntry (base : Word) (s : Arm64.State) (message : ByteList)
    (extent : Nat) (authority : Authority) : Prop where
  memory : (callMemory base s extent).Valid message authority
  input : EncodedByteList s.mem (s.readReg64 .x0) message
  image : LinkedImage base s.mem
  execute : ∀ p, (callMemory base s extent).image.Contains p → s.mem.perm p = some Arm64.Perm.rx →
    authority.executable p
  entry : s.pc = base
  stackAligned : s.spAligned = true
  stackSpace : 1056 ≤ s.sp.toNat
  running : s.status = .Running

def DirectRead (memory : CallMemory) (message : ByteList) (p : Word) : Prop :=
  memory.header.Contains p ∨ (memory.payload message).Contains p ∨ memory.frame.Contains p

structure PhysicalImage (memory : CallMemory) (message : ByteList) (m : Arm64.Memory) : Prop where
  literals : ∀ i < 712, m.canRead (memory.image.base + 1640#64 + BitVec.ofNat 64 i) 1 = true
  input : ∀ p, (memory.header.Contains p ∨ (memory.payload message).Contains p) →
    memory.image.Contains p → m.canRead p 1 = true

structure Invocation (base : Word) where
  state : Arm64.State
  message : ByteList
  extent : Nat
  authority : Authority
  caller : CallerEntry base state message extent authority
  physicalImage : Option (PLift (PhysicalImage (callMemory base state extent) message state.mem)) := none

abbrev Invocation.memory {base : Word} (call : Invocation base) := callMemory base call.state call.extent

def Invocation.replayMem {base : Word} (call : Invocation base) : Arm64.Memory :=
  match call.physicalImage with
  | none => logicalMemory call.memory call.message call.state.mem
  | some _ => restrictedImage call.memory call.message call.state.mem

def Invocation.view {base : Word} (call : Invocation base) : Arm64.State :=
  {call.state with mem := call.replayMem}

theorem Invocation.scoped {base : Word} (call : Invocation base) :
    ScopedPermissions call.memory.scope call.view.mem := by
  cases h : call.physicalImage with
  | none => simpa only [Invocation.view, Invocation.replayMem, h] using
      (Crypto.Keccak256.scoped_memory (m := call.state.mem) call.caller.memory)
  | some physical => simpa only [Invocation.view, Invocation.replayMem, h] using
      (restrictedImage_scoped (m := call.state.mem) call.caller.memory)

theorem Invocation.read64 {base : Word} (call : Invocation base) (p : Word) :
    call.view.mem.read64 p = call.state.mem.read64 p := by
  cases h : call.physicalImage with
  | none => simpa only [Invocation.view, Invocation.replayMem, h] using
      Crypto.Keccak256.logical_read64 call.memory call.message call.state.mem p
  | some physical => simpa only [Invocation.view, Invocation.replayMem, h] using
      restrictedImage_read64 call.memory call.message call.state.mem p

theorem Invocation.read8 {base : Word} (call : Invocation base) (p : Word) :
    call.view.mem.read8 p = call.state.mem.read8 p := by
  change call.replayMem.read8 p = _
  cases h : call.physicalImage <;> rw [Invocation.replayMem, h] <;> rfl

theorem Invocation.encoded {base : Word} (call : Invocation base) :
    EncodedByteList call.view.mem (call.view.readReg64 .x0) call.message := by
  refine ⟨(call.read64 _).trans call.caller.input.size, (call.read64 _).trans call.caller.input.offset,
    (call.read64 _).trans call.caller.input.count, ?_⟩
  intro i
  exact (call.read8 _).trans (call.caller.input.bytes i)

theorem Invocation.spanRead {base : Word} (call : Invocation base) (r : Region)
    (valid : r.Valid) (read : ∀ p, r.Contains p → DirectRead call.memory call.message p)
    (off count : Nat) (within : off + count ≤ r.bytes) :
    call.view.mem.canRead (r.base + BitVec.ofNat 64 off) count = true := by
  apply caller_region_read _ r valid _ off count within
  intro p hit
  have direct := read p hit
  have allowed : call.memory.reads call.message p := by
    rcases direct with hd | data | frame
    · exact .inl hd
    · exact .inr (.inl data)
    · exact .inr (.inr (.inl frame))
  cases h : call.physicalImage with
  | none => simpa only [Invocation.view, Invocation.replayMem, h] using
      (logical_read_one (m := call.state.mem) call.caller.memory allowed)
  | some physical =>
    have real (inside : call.memory.image.Contains p) : call.state.mem.canRead p 1 = true := by
      rcases direct with hd | data | frame
      · exact physical.down.input p (.inl hd) inside
      · exact physical.down.input p (.inr data) inside
      · exact (call.caller.memory.frameImage p ⟨frame, inside⟩).elim
    simpa only [Invocation.view, Invocation.replayMem, h] using
      (restrictedImage_readOne (m := call.state.mem) call.caller.memory allowed real)

theorem Invocation.spanImageRead {base : Word} (call : Invocation base) (off count : Nat)
    (first : 1640 ≤ off) (last : off + count ≤ 2352) :
    call.view.mem.canRead (base + BitVec.ofNat 64 off) count = true := by
  apply caller_read_of_bytes
  intro j hit
  let addr := base + BitVec.ofNat 64 (off + j)
  have inside : call.memory.image.Contains addr :=
    caller_region_contains_offset _ call.caller.memory.imageValid _ (by change off + j < 2352; omega)
  have pos : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j = addr := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have one : call.view.mem.canRead addr 1 = true := by
    cases h : call.physicalImage with
    | none =>
      simpa only [Invocation.view, Invocation.replayMem, h] using
        (logical_read_one (m := call.state.mem) call.caller.memory (.inr (.inr (.inr inside))))
    | some physical =>
      have loc : addr = base + 1640#64 + BitVec.ofNat 64 (off + j - 1640) := by
        dsimp [addr]
        rw [BitVec.add_assoc, ← show BitVec.ofNat 64 1640 = 1640#64 from rfl, ← BitVec.ofNat_add]
        rw [show 1640 + (off + j - 1640) = off + j by omega]
      have real := (congrArg (fun p : Word => call.state.mem.canRead p 1 = true) loc).mpr
        (physical.down.literals (off + j - 1640) (by omega))
      simpa only [Invocation.view, Invocation.replayMem, h] using
        (restrictedImage_imageRead (message := call.message) inside real)
  exact (congrArg (fun p : Word => call.view.mem.canRead p 1 = true) pos).mpr one

theorem Invocation.spanWrite {base : Word} (call : Invocation base) (r : Region)
    (valid : r.Valid) (write : ∀ p, r.Contains p → call.memory.scope.exclusive p)
    (off count : Nat) (within : off + count ≤ r.bytes) :
    call.view.mem.canWrite (r.base + BitVec.ofNat 64 off) count = true := by
  apply caller_region_write _ r valid _ off count within
  intro p hit
  cases h : call.physicalImage with
  | none => simpa only [Invocation.view, Invocation.replayMem, h] using
      (logical_write_one (m := call.state.mem) call.caller.memory (write p hit))
  | some physical => simpa only [Invocation.view, Invocation.replayMem, h] using
      (restrictedImage_writeOne (m := call.state.mem) call.caller.memory (write p hit))

theorem Invocation.codeSlice {base : Word} (call : Invocation base) (program : Arm64.Program)
    (off : Nat) (atBase : program.base = base + BitVec.ofNat 64 off)
    (fit : off + program.code.length ≤ 2352) (before : program.CodeLoaded call.state.mem) :
    program.CodeLoaded call.view.mem := by
  unfold Arm64.Program.CodeLoaded at before ⊢
  refine ⟨before.1, before.2.1, ?_⟩
  intro i inside
  let p := program.base + BitVec.ofNat 64 i
  have image : call.memory.image.Contains p := by
    unfold p
    rw [atBase, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.caller.memory.imageValid _ (by change off + i < 2352; omega)
  have original := before.2.2 i inside
  refine ⟨(call.read8 p).trans original.1, ?_, ?_⟩
  · change call.replayMem.perm p = _
    cases h : call.physicalImage with
    | none =>
      rw [Invocation.replayMem, h, Crypto.Keccak256.logical_perm, logicalPermission, if_pos image]
    | some physical =>
      simpa only [Invocation.replayMem, h] using
        (restrictedImage_rx (message := call.message) image original.2.1 original.2.2)
  · change call.replayMem.isLazyFree p = false
    cases h : call.physicalImage with
    | none =>
      simpa only [Invocation.replayMem, h] using Crypto.Keccak256.no_lazy call.memory call.message call.state.mem p
    | some physical =>
      simpa only [Invocation.replayMem, h] using restrictedImage_noLazy call.memory call.message call.state.mem p

end Crypto.SHA512Blocks.ARM64.Caller
