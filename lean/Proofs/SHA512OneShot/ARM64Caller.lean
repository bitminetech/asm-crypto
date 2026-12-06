import Proofs.SHA512Block.ARM64SeedWrapper
import Proofs.Keccak256.LogicalMemory
import Proofs.HMACSHA256.EncodedByteList
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.Reference (ByteList sha512InitialWord)
open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.SHA512Block.ARM64 (SeedRoutine seedWrapperProgram seedInitProgram seedFinalProgram blockProgram)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Keccak256 (CallMemory logicalMemory logicalPermission logical_read_one logical_write_one)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

def callMemory (base : Word) (s : Arm64.State) (extent : Nat) : CallMemory where
  input := ⟨s.readReg64 .x0, extent⟩
  digest := ⟨s.readReg64 .x1, 64⟩
  frame := ⟨s.sp - 1040#64, 1040⟩
  image := ⟨base, 2256⟩

structure LinkedImage (base : Word) (m : Arm64.Memory) : Prop where
  wrapper : (seedWrapperProgram base).CodeLoaded m
  init : (seedInitProgram (base + 112#64)).CodeLoaded m
  update : (SeedRoutine.update.image (base + 160#64)).CodeLoaded m
  final : (seedFinalProgram (base + 384#64)).CodeLoaded m
  blocks : (blockProgram (base + 624#64)).CodeLoaded m
  initial : ∀ i : Fin 8, m.read64 (base + 2192#64 + BitVec.ofNat 64 (8 * i.val)) = sha512InitialWord i
  constants : ∀ i : Fin 80, m.read64 (base + 1552#64 + BitVec.ofNat 64 (8 * i.val)) = roundConstant i

structure CallerEntry (base : Word) (s : Arm64.State) (message : ByteList)
    (extent : Nat) (authority : Authority) : Prop where
  memory : (callMemory base s extent).Valid message authority
  input : EncodedByteList s.mem (s.readReg64 .x0) message
  image : LinkedImage base s.mem
  execute : ∀ p, (callMemory base s extent).image.Contains p → s.mem.perm p = some Arm64.Perm.rx →
    authority.executable p
  entry : s.pc = base
  stackAligned : s.spAligned = true
  stackSpace : 1040 ≤ s.sp.toNat
  running : s.status = .Running

structure Invocation (base : Word) where
  state : Arm64.State
  message : ByteList
  extent : Nat
  authority : Authority
  caller : CallerEntry base state message extent authority

abbrev Invocation.memory {base : Word} (call : Invocation base) := callMemory base call.state call.extent

def Invocation.view {base : Word} (call : Invocation base) : Arm64.State :=
  {call.state with mem := logicalMemory call.memory call.message call.state.mem}

theorem Invocation.scoped {base : Word} (call : Invocation base) :
    ScopedPermissions call.memory.scope call.view.mem :=
  Crypto.Keccak256.scoped_memory call.caller.memory

theorem Invocation.encoded {base : Word} (call : Invocation base) :
    EncodedByteList call.view.mem (call.view.readReg64 .x0) call.message := by
  have projection := Crypto.Keccak256.logical_read64 call.memory call.message call.state.mem
  exact ⟨(projection _).trans call.caller.input.size, (projection _).trans call.caller.input.offset,
    (projection _).trans call.caller.input.count, call.caller.input.bytes⟩

theorem Invocation.spanRead {base : Word} (call : Invocation base) (r : Region)
    (valid : r.Valid) (read : ∀ p, r.Contains p → call.memory.reads call.message p)
    (off count : Nat) (within : off + count ≤ r.bytes) :
    call.view.mem.canRead (r.base + BitVec.ofNat 64 off) count = true :=
  caller_region_read _ r valid (fun _ h => logical_read_one call.caller.memory (read _ h)) off count within

theorem Invocation.spanWrite {base : Word} (call : Invocation base) (r : Region)
    (valid : r.Valid) (write : ∀ p, r.Contains p → call.memory.scope.exclusive p)
    (off count : Nat) (within : off + count ≤ r.bytes) :
    call.view.mem.canWrite (r.base + BitVec.ofNat 64 off) count = true :=
  caller_region_write _ r valid (fun _ h => logical_write_one call.caller.memory (write _ h)) off count within

theorem Invocation.codeSlice {base : Word} (call : Invocation base) (program : Arm64.Program)
    (off : Nat) (atBase : program.base = base + BitVec.ofNat 64 off)
    (fit : off + program.code.length ≤ 2256) (before : program.CodeLoaded call.state.mem) :
    program.CodeLoaded call.view.mem := by
  unfold Arm64.Program.CodeLoaded at before ⊢
  refine ⟨before.1, before.2.1, ?_⟩
  intro i inside
  let p := program.base + BitVec.ofNat 64 i
  have image : call.memory.image.Contains p := by
    unfold p
    rw [atBase, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.caller.memory.imageValid _ (by change off + i < 2256; omega)
  refine ⟨(before.2.2 i inside).1, ?_, Crypto.Keccak256.no_lazy call.memory call.message call.state.mem p⟩
  change call.view.mem.perm p = _
  rw [show call.view.mem.perm p = _ from Crypto.Keccak256.logical_perm call.memory call.message call.state.mem p,
    logicalPermission, if_pos image]

end Crypto.SHA512OneShot.ARM64
