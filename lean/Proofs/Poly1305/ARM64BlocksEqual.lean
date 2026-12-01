import Proofs.Poly1305.ARM64BlocksABI
import Proofs.Poly1305.ARM64Scheduling
import Proofs.HMACSHA256.BorrowedNative
import Proofs.ARM64.ImportedScheduledGuarantees

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)

def blocksStateRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 64⟩
def blocksAccumulatorRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 24⟩
def blocksDataRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, remaining s⟩
def blocksStackRegion (s : Arm64.State) : Region := ⟨stackFloor s, 16⟩
def blocksCodeRegion (base : Word) : Region := ⟨base, blocksSize⟩

def blocksScope (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (blocksDataRegion s).Contains p ∨ (blocksCodeRegion base).Contains p
  exclusive p := (blocksStateRegion s).Contains p ∨ (blocksStackRegion s).Contains p

structure BlocksInvocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  code : (blocksImage base).CodeLoaded cpu.mem
  live : cpu.status = .Running
  alignedStack : (stackFloor cpu).toNat % 16 = 0
  alignedState : (blocksStateRegion cpu).base.toNat % 8 = 0
  alignedData : (blocksDataRegion cpu).base.toNat % 8 = 0
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  stateExtent : (blocksStateRegion cpu).Valid
  dataExtent : (blocksDataRegion cpu).Valid
  stackExtent : (blocksStackRegion cpu).Valid
  codeExtent : (blocksCodeRegion base).Valid
  stateData : (blocksStateRegion cpu).Disjoint (blocksDataRegion cpu)
  stateStack : (blocksStateRegion cpu).Disjoint (blocksStackRegion cpu)
  stateCode : (blocksStateRegion cpu).Disjoint (blocksCodeRegion base)
  stackData : (blocksStackRegion cpu).Disjoint (blocksDataRegion cpu)
  stackCode : (blocksStackRegion cpu).Disjoint (blocksCodeRegion base)
  stateRead : ∀ p, (blocksStateRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stateWrite : ∀ p, (blocksAccumulatorRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  dataRead : ∀ p, (blocksDataRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackRead : ∀ p, (blocksStackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (blocksStackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (blocksScope base cpu) cpu.mem
  pad : Bool
  padBit : cpu.readReg64 .x3 = BitVec.ofNat 64 pad.toNat
  reduced : stateAccumulator cpu.mem (blocksStateRegion cpu).base < 4 * radix ^ 2 + radix
  lowKey : limb cpu 3 = clampLow (limb cpu 3)
  highKey : limb cpu 4 = clampHigh (limb cpu 4)
  keyScale : (limb cpu 5).toNat = (limb cpu 4).toNat + (limb cpu 4).toNat / 4

def BlocksInvocation.Environment {base : Word} (call : BlocksInvocation base) :=
  BorrowEnvironment (blocksScope base call.cpu) (fun _ => True)

private theorem BlocksInvocation.accExtent {base : Word} (call : BlocksInvocation base) :
    (blocksAccumulatorRegion call.cpu).Valid := by
  have state := call.stateExtent
  change (call.cpu.readReg64 .x0).toNat + 64 ≤ 2 ^ 64 at state
  change (call.cpu.readReg64 .x0).toNat + 24 ≤ 2 ^ 64
  omega

private theorem BlocksInvocation.entry {base : Word} (call : BlocksInvocation base) : BlocksEntry call.cpu call.pad := by
  refine ⟨⟨?_, ?_, call.alignedStack⟩, call.padBit, call.reduced, ?_, ?_, ?_, call.keyScale,
    caller_region_read _ _ call.stackExtent call.stackRead, caller_region_write _ _ call.stackExtent call.stackWrite,
    caller_region_read _ _ call.dataExtent call.dataRead, ?_, ?_⟩
  · intro i hi
    exact caller_region_read _ _ call.stateExtent call.stateRead (8 * i) 8 (by change 8 * i + 8 ≤ 64; omega)
  · intro i hi
    exact caller_region_write _ _ call.accExtent call.stateWrite (8 * i) 8 (by change 8 * i + 8 ≤ 24; omega)
  · rw [call.lowKey]
    exact clampLow_lt _
  · rw [call.highKey]
    exact clampHigh_lt _
  · rw [call.highKey]
    exact clampHigh_divisible _
  · intro i hi
    apply caller_outside_delta (blocksStackRegion call.cpu) call.stackExtent
    intro hit
    exact call.stackData _ ⟨hit, caller_region_contains_offset _ call.dataExtent _ hi⟩
  · intro i hi
    apply caller_outside_delta (blocksStackRegion call.cpu) call.stackExtent
    intro hit
    exact call.stateStack _ ⟨caller_region_contains_offset _ call.stateExtent _ hi, hit⟩

def nativeAccumulator {base : Word} (call : BlocksInvocation base) (out : Arm64.State) : Nat :=
  stateAccumulator out.mem (blocksStateRegion call.cpu).base

structure BlocksResult {base : Word} (call : BlocksInvocation base) (out : Arm64.State) : Prop where
  reference : nativeAccumulator call out % modulus =
    absorb (packWords (limb call.cpu 3) (limb call.cpu 4))
      (nativeAccumulator call call.cpu)
      (paddedBlocks (messageAt call.cpu.mem (blocksDataRegion call.cpu).base (remaining call.cpu)) call.pad) % modulus
  reduced : nativeAccumulator call out < 4 * radix ^ 2 + radix
  returns : out.pc = call.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI call.cpu out
  unchanged : ∀ p, (blocksScope base call.cpu).protected p → ¬(blocksStackRegion call.cpu).Contains p →
    ¬(blocksAccumulatorRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

set_option maxHeartbeats 5300000 in
private theorem scheduled_blocks {base : Word} (call : BlocksInvocation base) (env : call.Environment) :
    ∃ out serial obs, Replay (blocksImage base) call.cpu (blocksPath (remaining call.cpu)) obs serial ∧
      ScheduledExecution (blocksImage base) env 0 call.cpu obs out ∧
      obs.length ≤ 90 * remaining call.cpu + 11 ∧ BlocksResult call out ∧
      ∀ e ∈ obs, CallAccess (blocksScope base call.cpu) (observedAccessEvent e) := by
  obtain ⟨serial, obs, fetched, proved⟩ := run_blocks call.cpu call.pad call.pc call.code call.live call.entry
  have valid := blocks_path_allowed (remaining call.cpu)
  obtain ⟨out, actual, sameCPU, sameMemory⟩ := fetched.scheduled valid env call.permissions 0 call.cpu rfl (fun _ _ => rfl)
  have serialABI := blocks_abi fetched proved.stack
  let p := (blocksStateRegion call.cpu).base
  have word (i : Nat) (inside : i < 3) :
      out.mem.read64 (p + BitVec.ofNat 64 (8 * i)) = serial.mem.read64 (p + BitVec.ofNat 64 (8 * i)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have owned := caller_region_contains_offset _ call.stateExtent (8 * i + j.val) (by
      change 8 * i + j.val < 64
      have := j.isLt
      omega)
    exact (sameMemory _ (.inr (.inl owned))).symm
  have accumulator : nativeAccumulator call out = nativeAccumulator call serial := by
    unfold nativeAccumulator stateAccumulator
    have first : out.mem.read64 p = serial.mem.read64 p := by simpa using word 0 (by decide)
    have second : out.mem.read64 (p + 8#64) = serial.mem.read64 (p + 8#64) := word 1 (by decide)
    have high : out.mem.read64 (p + 16#64) = serial.mem.read64 (p + 16#64) := word 2 (by decide)
    change accValue (out.mem.read64 p) (out.mem.read64 (p + 8#64)) (out.mem.read64 (p + 16#64)) =
      accValue (serial.mem.read64 p) (serial.mem.read64 (p + 8#64)) (serial.mem.read64 (p + 16#64))
    rw [first, second, high]
  refine ⟨out, serial, obs, fetched, actual, fetched.event_count ▸ blocks_path_bound _, ?_,
    fetched.borrowed_accesses valid call.permissions⟩
  refine ⟨?_, ?_, (congrArg Arm64.State.pc sameCPU).symm.trans proved.returns,
    (congrArg Arm64.State.status sameCPU).symm.trans proved.running,
    modeled_abi_of_projection _ _ _ _ rfl sameCPU serialABI, ?_⟩
  · rw [accumulator]
    exact proved.reference
  · rw [accumulator]
    exact proved.reduced
  · intro a owned stack output
    exact (sameMemory a owned).symm.trans (proved.frame a
      (caller_outside_delta _ call.stackExtent a stack) (caller_outside_delta _ call.accExtent a output))

def blocksSpecification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := BlocksInvocation
  Environment := BlocksInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => blocksScope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := BlocksResult
  stepBound := fun call => 90 * remaining call.cpu + 11
  scheduled := fun {base} call env events out => ScheduledExecution (blocksImage base) env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    ScheduledExecution (blocksImage base) env 0 call.cpu events out ∧ cost = events.length
  samePublic := fun {base} a b => SameBlockPublic base a.cpu b.cpu

namespace poly1305_blocks

def requirements : Stateless.Requirements := blocksSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine blocksSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, _, events, _, native, bound, result, allowed⟩ := scheduled_blocks call env
    exact ⟨out, events, native, bound, result, fun e he access ha =>
      (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, _, obsA, serialA, actualA, _, _, _⟩ := scheduled_blocks a envA
    obtain ⟨outB, _, obsB, serialB, actualB, _, _, _⟩ := scheduled_blocks b envB
    have count : remaining a.cpu = remaining b.cpu := congrArg BitVec.toNat same.count
    rw [← count] at serialB
    rw [← blocks_public_trace serialA serialB same] at actualB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

end poly1305_blocks
end Crypto.Poly1305.ARM64
