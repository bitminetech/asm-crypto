import Proofs.Poly1305.BlocksReference
import Proofs.Poly1305.BlocksPermissionView
import Proofs.Poly1305.ARM64InitEqual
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
def blocksDataRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, blocksInputCount s⟩
def blocksControlRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x2, 16⟩
def blocksStackRegion (s : Arm64.State) : Region := ⟨stackFloor s, 16⟩
def blocksCodeRegion (base : Word) : Region := ⟨base, blocksSize⟩

def blocksScope (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (blocksControlRegion s).Contains p ∨ (blocksDataRegion s).Contains p ∨ (blocksCodeRegion base).Contains p
  exclusive p := (blocksStateRegion s).Contains p ∨ (blocksStackRegion s).Contains p

structure BlocksInvocation (base : Word) where
  cpu : Arm64.State
  fpcr : BitVec 32
  pc : cpu.pc = base
  code : (blocksImage base).CodeLoaded cpu.mem
  live : cpu.status = .Running
  alignedStack : (stackFloor cpu).toNat % 16 = 0
  alignedState : (blocksStateRegion cpu).base.toNat % 8 = 0
  alignedData : (blocksDataRegion cpu).base.toNat % 8 = 0
  alignedControl : (blocksControlRegion cpu).base.toNat % 8 = 0
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  stateExtent : (blocksStateRegion cpu).Valid
  dataCapacity : Nat
  dataExtentValid : (Region.mk (blocksDataRegion cpu).base dataCapacity).Valid
  dataFits : (blocksDataRegion cpu).bytes ≤ dataCapacity
  controlExtent : (blocksControlRegion cpu).Valid
  stackExtent : (blocksStackRegion cpu).Valid
  codeExtent : (blocksCodeRegion base).Valid
  stateData : (blocksStateRegion cpu).Disjoint (blocksDataRegion cpu)
  stateStack : (blocksStateRegion cpu).Disjoint (blocksStackRegion cpu)
  stateCode : (blocksStateRegion cpu).Disjoint (blocksCodeRegion base)
  stateControl : (blocksStateRegion cpu).Disjoint (blocksControlRegion cpu)
  stackControl : (blocksStackRegion cpu).Disjoint (blocksControlRegion cpu)
  stackData : (blocksStackRegion cpu).Disjoint (blocksDataRegion cpu)
  stackCode : (blocksStackRegion cpu).Disjoint (blocksCodeRegion base)
  stateRead : ∀ p, (blocksStateRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stateWrite : ∀ p, (blocksAccumulatorRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  dataRead : ∀ p, (blocksDataRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  controlRead : ∀ p, (blocksControlRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackRead : ∀ p, (blocksStackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (blocksStackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  pad : Bool
  padBit : blocksPadWord cpu = BitVec.ofNat 64 pad.toNat
  reduced : stateAccumulator cpu.mem (blocksStateRegion cpu).base < 4 * radix ^ 2 + radix
  lowKey : limb cpu 3 = clampLow (limb cpu 3)
  highKey : limb cpu 4 = clampHigh (limb cpu 4)
  keyScale : (limb cpu 5).toNat = (limb cpu 4).toNat + (limb cpu 4).toNat / 4

def BlocksInvocation.Environment {base : Word} (call : BlocksInvocation base) :=
  BorrowEnvironment (blocksScope base call.cpu) (fun _ => True)

private theorem BlocksInvocation.dataExtent {base : Word} (call : BlocksInvocation base) :
    (blocksDataRegion call.cpu).Valid :=
  Nat.le_trans (Nat.add_le_add_left call.dataFits _) call.dataExtentValid

private theorem BlocksInvocation.accExtent {base : Word} (call : BlocksInvocation base) :
    (blocksAccumulatorRegion call.cpu).Valid := by
  have state := call.stateExtent
  change (call.cpu.readReg64 .x0).toNat + 64 ≤ 2 ^ 64 at state
  change (call.cpu.readReg64 .x0).toNat + 24 ≤ 2 ^ 64
  omega

private theorem BlocksInvocation.entry {base : Word} (call : BlocksInvocation base) : BlocksEntry call.cpu call.pad := by
  refine ⟨⟨?_, ?_, ?_, ?_, call.alignedStack⟩, call.padBit, call.reduced, ?_, ?_, ?_, call.keyScale,
    caller_region_read _ _ call.stackExtent call.stackRead, caller_region_write _ _ call.stackExtent call.stackWrite,
    caller_region_read _ _ call.dataExtent call.dataRead, ?_, ?_⟩
  · intro i hi
    exact caller_region_read _ _ call.stateExtent call.stateRead (8 * i) 8 (by change 8 * i + 8 ≤ 64; omega)
  · intro i hi
    exact caller_region_write _ _ call.accExtent call.stateWrite (8 * i) 8 (by change 8 * i + 8 ≤ 24; omega)
  · simpa using caller_region_read _ _ call.controlExtent call.controlRead 0 8 (by change 0 + 8 ≤ 16; decide)
  · exact caller_region_read _ _ call.controlExtent call.controlRead 8 8 (by change 8 + 8 ≤ 16; decide)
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

private noncomputable def BlocksInvocation.view {base : Word} (call : BlocksInvocation base) : Arm64.State :=
  {call.cpu with mem := blocksPermissionView (blocksScope base call.cpu) call.cpu.mem}

private theorem BlocksInvocation.view_data {base : Word} (call : BlocksInvocation base) :
    blocksDataRegion call.view = blocksDataRegion call.cpu := by
  change (⟨call.cpu.readReg64 .x1, ((blocksPermissionView _ _).read64 (call.cpu.readReg64 .x2)).toNat⟩ : Region) =
    blocksDataRegion call.cpu
  rw [blocksView_read64]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2100000 in
private noncomputable def BlocksInvocation.restrict {base : Word} (call : BlocksInvocation base) :
    BlocksInvocation base where
  cpu := call.view
  fpcr := call.fpcr
  pc := call.pc
  code := by
    have code := call.code
    unfold Arm64.Program.CodeLoaded at code ⊢
    obtain ⟨align, valid, image⟩ := code
    refine ⟨align, valid, fun i hi => ?_⟩
    obtain ⟨bytes, perm, lazy⟩ := image i hi
    have codeLength : (blocksImage base).code.length = blocksSize := by
      change (blocksImage 0#64).code.length = blocksSize
      decide +kernel
    rw [codeLength] at hi
    have held : (blocksScope base call.cpu).protected (base + BitVec.ofNat 64 i) :=
      .inl (.inr (.inr (caller_region_contains_offset _ call.codeExtent i hi)))
    have read := blocksView_permission held perm
    exact ⟨(blocksView_read8 _ _ _).trans bytes, read.1, read.2.trans lazy⟩
  live := call.live
  alignedStack := call.alignedStack
  alignedState := call.alignedState
  alignedData := by rw [call.view_data]; exact call.alignedData
  alignedControl := call.alignedControl
  alignedReturn := call.alignedReturn
  stateExtent := call.stateExtent
  dataCapacity := call.dataCapacity
  dataExtentValid := by rw [call.view_data]; exact call.dataExtentValid
  dataFits := by rw [call.view_data]; exact call.dataFits
  controlExtent := call.controlExtent
  stackExtent := call.stackExtent
  codeExtent := call.codeExtent
  stateData := by rw [call.view_data]; exact call.stateData
  stateStack := call.stateStack
  stateCode := call.stateCode
  stateControl := call.stateControl
  stackControl := call.stackControl
  stackData := by rw [call.view_data]; exact call.stackData
  stackCode := call.stackCode
  stateRead p h := blocksView_read _ _ p (.inr (.inl h)) (call.stateRead p h)
  stateWrite p h := by
    have inState : (blocksStateRegion call.cpu).Contains p :=
       ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (by decide : 24 ≤ 64) _)⟩
    exact blocksView_write _ _ p (.inl inState) (call.stateWrite p h)
  dataRead p h := by
    rw [call.view_data] at h
    exact blocksView_read _ _ p (.inl (.inr (.inl h))) (call.dataRead p h)
  controlRead p h := blocksView_read _ _ p (.inl (.inl h)) (call.controlRead p h)
  stackRead p h := blocksView_read _ _ p (.inr (.inr h)) (call.stackRead p h)
  stackWrite p h := blocksView_write _ _ p (.inr h) (call.stackWrite p h)
  pad := call.pad
  padBit := by simpa [BlocksInvocation.view, blocksPadWord] using call.padBit
  reduced := by simpa [BlocksInvocation.view, blocksStateRegion, stateAccumulator] using call.reduced
  lowKey := by simpa [BlocksInvocation.view, limb] using call.lowKey
  highKey := by simpa [BlocksInvocation.view, limb] using call.highKey
  keyScale := by simpa [BlocksInvocation.view, limb] using call.keyScale

private theorem blocks_owned {base : Word} (call : BlocksInvocation base) {serial obs}
    (run : Replay (blocksImage base) call.cpu (blocksPath (blocksInputCount call.cpu)) obs serial) :
    ∀ e ∈ obs, CallAccess (blocksScope base call.cpu) (observedAccessEvent e) := by
  let restricted := call.restrict
  obtain ⟨_, trace, replay, _⟩ :=
    run_blocks restricted.cpu restricted.pad restricted.pc restricted.code restricted.live restricted.entry
  have samePublic : SameBlockPublic base call.cpu restricted.cpu :=
    SameBlockPublic.entry call.pc restricted.pc rfl rfl rfl rfl
      (by
        change call.cpu.mem.read64 (call.cpu.readReg64 .x2) =
          (blocksPermissionView _ _).read64 (call.cpu.readReg64 .x2)
        exact (blocksView_read64 _ _ _).symm) rfl
  have count : blocksInputCount restricted.cpu = blocksInputCount call.cpu := by
    exact congrArg BitVec.toNat (samePublic.control (by simp [blockIndex, call.pc])).symm
  rw [count] at replay
  rw [blocks_public_trace run replay samePublic]
  exact replay.borrowed_accesses (blocks_path_allowed _) blocksView_arm

def nativeAccumulator {base : Word} (call : BlocksInvocation base) (out : Arm64.State) : Nat :=
  stateAccumulator out.mem (blocksStateRegion call.cpu).base

structure BlocksResult {base : Word} (call : BlocksInvocation base) (out : Arm64.State) : Prop where
  reference : BlocksRefines (packWords (limb call.cpu 3) (limb call.cpu 4)) (nativeAccumulator call call.cpu)
    (messageAt call.cpu.mem (blocksDataRegion call.cpu).base (blocksInputCount call.cpu)) call.pad (nativeAccumulator call out)
  status : out.readReg64 .x0 = 0#64
  reduced : nativeAccumulator call out < 4 * radix ^ 2 + radix
  returns : out.pc = call.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI call.cpu out
  unchanged : ∀ p, (blocksScope base call.cpu).protected p → ¬(blocksStackRegion call.cpu).Contains p →
    ¬(blocksAccumulatorRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p
  zeroAccumulator : blocksInputCount call.cpu = 0 → nativeAccumulator call out = nativeAccumulator call call.cpu

set_option maxHeartbeats 5300000 in
private theorem scheduled_blocks {base : Word} (call : BlocksInvocation base) (env : call.Environment) :
    ∃ out serial obs, Replay (blocksImage base) call.cpu (blocksPath (blocksInputCount call.cpu)) obs serial ∧
      ScheduledExecution (blocksImage base) env 0 call.cpu obs out ∧
      obs.length ≤ 90 * blocksInputCount call.cpu + 12 ∧ BlocksResult call out ∧
      ∀ e ∈ obs, CallAccess (blocksScope base call.cpu) (observedAccessEvent e) := by
  obtain ⟨serial, obs, fetched, proved⟩ := run_blocks call.cpu call.pad call.pc call.code call.live call.entry
  have valid := blocks_path_allowed (blocksInputCount call.cpu)
  have owned := blocks_owned call fetched
  obtain ⟨out, actual, sameCPU, sameMemory⟩ := fetched.scheduled_accesses valid env owned 0 call.cpu rfl (fun _ _ => rfl)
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
  have zeroAccumulator (empty : blocksInputCount call.cpu = 0) :
      nativeAccumulator call out = nativeAccumulator call call.cpu := by
    have exactValue : nativeAccumulator call serial =
        nativeAbsorb (limb call.cpu 3).toNat (limb call.cpu 4).toNat (nativeAccumulator call call.cpu)
          (messageChunks (messageAt call.cpu.mem (call.cpu.readReg64 .x1) (blocksInputCount call.cpu))) call.pad :=
      proved.exactAccumulator
    rw [accumulator, exactValue, empty, blocks_native_empty]
  refine ⟨out, serial, obs, fetched, actual, fetched.event_count ▸ blocks_path_bound _, ?_,
    owned⟩
  refine ⟨?_, ?_, ?_, (congrArg Arm64.State.pc sameCPU).symm.trans proved.returns,
    (congrArg Arm64.State.status sameCPU).symm.trans proved.running,
    modeled_abi_of_projection _ _ _ _ rfl sameCPU serialABI, ?_, zeroAccumulator⟩
  · rw [accumulator]
    exact proved.reference
  · simpa only [projection_read64] using
      (congrArg (fun s : Arm64.State => s.readReg64 .x0) sameCPU).symm.trans
        (show (CPUProjection serial).readReg64 .x0 = 0#64 by simpa only [projection_read64] using proved.status)
  · rw [accumulator]
    exact proved.reduced
  · intro a owned stack output
    exact (sameMemory a owned).symm.trans (proved.frame a
      (caller_outside_delta _ call.stackExtent a stack) (caller_outside_delta _ call.accExtent a output))

theorem blocks_preservesFPCR {base scope} {env : BorrowEnvironment scope (fun _ => True)}
    {hardware ambient before trace out}
    (run : FramedInitSchedule (blocksImage base) env hardware ambient 0 before trace out)
    (scalarFrames : ∀ op s t, localInstruction op = true → hardware op s t → t.fpcr = s.fpcr)
    (ambientFrames : ∀ n s, (ambient n s).fpcr = s.fpcr) :
    out.fpcr = before.fpcr :=
  run.preservesFPCR scalarFrames ambientFrames

def blocksSpecification : BorrowedNative where
  State := Crypto.ARM64.CallFrame.State
  Event := InstructionObservation
  Call := BlocksInvocation
  Environment := BlocksInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => blocksScope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result call out := BlocksResult call out.cpu ∧ out.fpcr = call.fpcr
  stepBound := fun call => 90 * blocksInputCount call.cpu + 12
  scheduled := fun {base} call env events out =>
    ScheduledExecution (blocksImage base) env 0 call.cpu events out.cpu ∧
    FramedInitSchedule (blocksImage base) env initFramedStep (initFramedAmbient env) 0 ⟨call.cpu, call.fpcr⟩ events out
  costed := fun {base} call env _ events out cost =>
    ScheduledExecution (blocksImage base) env 0 call.cpu events out.cpu ∧
    FramedInitSchedule (blocksImage base) env initFramedStep (initFramedAmbient env) 0 ⟨call.cpu, call.fpcr⟩ events out ∧
    cost = events.length
  samePublic := fun {base} a b => SameBlockPublic base a.cpu b.cpu ∧ a.pad = b.pad

namespace poly1305_blocks

def requirements : Stateless.Requirements := blocksSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine blocksSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, _, events, _, native, bound, result, allowed⟩ := scheduled_blocks call env
    exact ⟨⟨out, call.fpcr⟩, events, ⟨native, native.initFramed call.fpcr⟩, bound, ⟨result, rfl⟩, fun e he access ha =>
      (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, _, obsA, serialA, actualA, _, _, _⟩ := scheduled_blocks a envA
    obtain ⟨outB, _, obsB, serialB, actualB, _, _, _⟩ := scheduled_blocks b envB
    have count : blocksInputCount a.cpu = blocksInputCount b.cpu :=
      congrArg BitVec.toNat (same.1.control (by simp [blockIndex, a.pc]))
    rw [← count] at serialB
    rw [← blocks_public_trace serialA serialB same.1] at actualB
    exact ⟨⟨outA, a.fpcr⟩, ⟨outB, b.fpcr⟩, obsA, obsA.length,
      ⟨actualA, actualA.initFramed a.fpcr, rfl⟩, ⟨actualB, actualB.initFramed b.fpcr, rfl⟩⟩
  · intro base call env profile events out cost h
    exact ⟨h.1, h.2.1⟩

end poly1305_blocks
end Crypto.Poly1305.ARM64
