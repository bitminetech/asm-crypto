import Proofs.ChaCha20.ARM64BlockTrace
import Models.ARM64CallFrame
import Proofs.Poly1305.BlocksPermissionView
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Poly1305 (blocksPermissionView blocksView_read8 blocksView_permission blocksView_read blocksView_write blocksView_arm)
abbrev FramedState := Crypto.ARM64.CallFrame.State

def blockFramedStep (instruction : Arm64.Instr) (before after : FramedState) : Prop :=
  after = ⟨execute instruction before.cpu, before.fpcr⟩

def blockFramedAmbient {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (tick : Nat) (state : FramedState) : FramedState :=
  ⟨env.advance tick state.cpu, state.fpcr⟩

def blockKeyRegion (s : Arm64.State) : Region := ⟨key s, 32⟩
def blockCounterRegion (s : Arm64.State) : Region := ⟨counterPtr s, 4⟩
def blockNonceRegion (s : Arm64.State) : Region := ⟨nonce s, 12⟩
def blockOutputRegion (s : Arm64.State) : Region := ⟨destination s, 64⟩
def blockFrameRegion (s : Arm64.State) : Region := ⟨frameBase s, 32⟩
def blockImageRegion (base : Address) : Region := ⟨base, blockSize⟩

def blockScope (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (blockKeyRegion s).Contains p ∨ (blockNonceRegion s).Contains p ∨ (blockImageRegion base).Contains p ∨ (blockCounterRegion s).Contains p
  exclusive p := (blockFrameRegion s).Contains p ∨ (blockOutputRegion s).Contains p

structure BlockInvocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  code : BlockLoaded base cpu.mem
  running : cpu.status = .Running
  stackAligned : cpu.spAligned = true
  keyAligned : (key cpu).toNat % 8 = 0
  counterAligned : (counterPtr cpu).toNat % 8 = 0
  nonceAligned : (nonce cpu).toNat % 8 = 0
  outputAligned : (destination cpu).toNat % 8 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  keyExtent : (blockKeyRegion cpu).Valid
  counterExtent : (blockCounterRegion cpu).Valid
  nonceExtent : (blockNonceRegion cpu).Valid
  outputExtent : (blockOutputRegion cpu).Valid
  frameExtent : (blockFrameRegion cpu).Valid
  imageExtent : (blockImageRegion base).Valid
  keyFrame : (blockKeyRegion cpu).Disjoint (blockFrameRegion cpu)
  counterFrame : (blockCounterRegion cpu).Disjoint (blockFrameRegion cpu)
  nonceFrame : (blockNonceRegion cpu).Disjoint (blockFrameRegion cpu)
  outputKey : (blockOutputRegion cpu).Disjoint (blockKeyRegion cpu)
  outputCounter : (blockOutputRegion cpu).Disjoint (blockCounterRegion cpu)
  outputNonce : (blockOutputRegion cpu).Disjoint (blockNonceRegion cpu)
  outputFrame : (blockOutputRegion cpu).Disjoint (blockFrameRegion cpu)
  imageFrame : (blockImageRegion base).Disjoint (blockFrameRegion cpu)
  imageOutput : (blockImageRegion base).Disjoint (blockOutputRegion cpu)
  keyRead : ∀ p, (blockKeyRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  counterRead : ∀ p, (blockCounterRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  nonceRead : ∀ p, (blockNonceRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  frameRead : ∀ p, (blockFrameRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  frameWrite : ∀ p, (blockFrameRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWrite : ∀ p, (blockOutputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  fpcr : BitVec 32

def BlockInvocation.Environment {base : Address} (call : BlockInvocation base) :=
  BorrowEnvironment (blockScope base call.cpu) (fun _ => True)

theorem BlockInvocation.entry {base : Address} (call : BlockInvocation base) : BlockEntry call.cpu := by
  refine ⟨call.running, call.stackAligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact caller_region_read _ _ call.frameExtent call.frameRead (8 * i) 8 (by change _ ≤ 32; omega)
  · intro i hi
    exact caller_region_write _ _ call.frameExtent call.frameWrite (8 * i) 8 (by change _ ≤ 32; omega)
  · intro i hi
    exact caller_region_read _ _ call.keyExtent call.keyRead (4 * i) 4 (by change _ ≤ 32; omega)
  · simpa using caller_region_read _ _ call.counterExtent call.counterRead 0 4 (by change 0 + 4 ≤ 4; decide)
  · intro i hi
    exact caller_region_read _ _ call.nonceExtent call.nonceRead (4 * i) 4 (by change _ ≤ 12; omega)
  · intro i hi
    apply caller_outside_delta (blockFrameRegion call.cpu) call.frameExtent
    intro overlap
    exact call.keyFrame _ ⟨caller_region_contains_offset _ call.keyExtent i hi, overlap⟩
  · intro i hi
    apply caller_outside_delta (blockFrameRegion call.cpu) call.frameExtent
    intro overlap
    exact call.counterFrame _ ⟨caller_region_contains_offset _ call.counterExtent i hi, overlap⟩
  · intro i hi
    apply caller_outside_delta (blockFrameRegion call.cpu) call.frameExtent
    intro overlap
    exact call.nonceFrame _ ⟨caller_region_contains_offset _ call.nonceExtent i hi, overlap⟩
  · intro i hi
    exact caller_region_write _ _ call.outputExtent call.outputWrite (4 * i) 4 (by change _ ≤ 64; omega)

private noncomputable def BlockInvocation.proofView {base : Address} (call : BlockInvocation base) :
    BlockInvocation base where
  cpu := {call.cpu with mem := blocksPermissionView (blockScope base call.cpu) call.cpu.mem}
  code := by
    have source : (prefixProgram base blockSize).CodeLoaded call.cpu.mem := call.code
    change (prefixProgram base blockSize).CodeLoaded _
    unfold Arm64.Program.CodeLoaded at source ⊢
    obtain ⟨aligned, valid, bytes⟩ := source
    refine ⟨aligned, valid, fun i hi => ?_⟩
    obtain ⟨value, rx, lazy⟩ := bytes i hi
    have size : (prefixProgram base blockSize).code.length = (blockImageRegion base).bytes := by
      change (prefixProgram 0#64 blockSize).code.length = (blockImageRegion 0#64).bytes
      decide +kernel
    have owned : (blockScope base call.cpu).protected _ :=
      .inl (.inr (.inr (.inl (caller_region_contains_offset _ call.imageExtent i (size ▸ hi)))))
    have grant := blocksView_permission owned rx
    exact ⟨(blocksView_read8 _ _ _).trans value, grant.1, grant.2.trans lazy⟩
  keyRead p h := blocksView_read _ _ p (.inl (.inl h)) (call.keyRead p h)
  counterRead p h := blocksView_read _ _ p (.inl (.inr (.inr (.inr h)))) (call.counterRead p h)
  nonceRead p h := blocksView_read _ _ p (.inl (.inr (.inl h))) (call.nonceRead p h)
  frameRead p h := blocksView_read _ _ p (.inr (.inl h)) (call.frameRead p h)
  frameWrite p h := blocksView_write _ _ p (.inl h) (call.frameWrite p h)
  outputWrite p h := blocksView_write _ _ p (.inr h) (call.outputWrite p h)
  __ := call

private theorem block_owned {base : Address} (call : BlockInvocation base) {events}
    (run : Replay base call.cpu blockPath events (runBlock call.cpu)) :
    ∀ e ∈ events, CallAccess (blockScope base call.cpu) (observedAccessEvent e) := by
  obtain ⟨other, replay⟩ := block_replay_prefix call.proofView.cpu call.proofView.entry call.proofView.pc call.proofView.code
  have same : SameBlockAddresses call.cpu call.proofView.cpu := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have trace := block_public_trace_prefix call.cpu call.proofView.cpu call.entry call.proofView.entry same
    call.pc call.proofView.pc call.code run replay
  rw [trace]
  exact replay.borrowed_accesses (permitted_list_is_local _ block_path_permitted) blocksView_arm

structure NativeBlockResult {base : Address} (call : BlockInvocation base) (out : Arm64.State) : Prop where
  output : readBytes out.mem (destination call.cpu) 64 =
    Crypto.Reference.chacha20Block (readBytes call.cpu.mem (key call.cpu) 32)
      (UInt32.ofBitVec (counter call.cpu)) (readBytes call.cpu.mem (nonce call.cpu) 12)
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = call.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI call.cpu out
  outside : ∀ p, (blockScope base call.cpu).protected p →
    ¬(blockFrameRegion call.cpu).Contains p → ¬(blockOutputRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p

private theorem Replay.keeps_context {base : Address} {s t : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (run : Replay base s code events t)
    (ordinary : code.all permittedInstruction = true) : returnStable t = returnStable s := by
  induction run with
  | nil => rfl
  | @step s out i tail obs _ _ next ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ordinary
    have running : (execute i s).status = .Running := by cases next <;> assumption
    exact (ih ordinary.2).trans (Crypto.Keccak256.ARM64.scalar_preserves_context i s ordinary.1 running)

theorem block_replay_abi {base : Address} {s t : Arm64.State} {events : List InstructionObservation}
    (replay : Replay base s blockPath events t) (result : BlockResult s t) : ModeledCPUABI s t :=
  modeled_cpu_abi s t (replay.keeps_context block_path_permitted) result.savedRegisters result.stack

attribute [local irreducible] runBlock

private theorem native_result {base : Address} (call : BlockInvocation base) (serial out : Arm64.State)
    (result : BlockResult call.cpu serial) (context : returnStable serial = returnStable call.cpu)
    (cpu : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (blockScope base call.cpu).protected serial.mem out.mem) :
    NativeBlockResult call out := by
  have stack := (congrArg Arm64.State.sp cpu).symm.trans result.stack
  have same (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun c : Arm64.State => c.readReg64 r) cpu.symm
  have saved : nonvolatile out = nonvolatile call.cpu := by
    trans nonvolatile serial
    · funext i
      exact same _
    · exact result.savedRegisters
  have modeled := modeled_cpu_abi _ _ context result.savedRegisters result.stack
  have vregs : out.vregs = serial.vregs := by
    change (CPUProjection out).vregs = (CPUProjection serial).vregs
    exact congrArg Arm64.State.vregs cpu.symm
  have fpsr : out.fpsr = serial.fpsr := by
    change (CPUProjection out).fpsr = (CPUProjection serial).fpsr
    exact congrArg Arm64.State.fpsr cpu.symm
  have tp : out.tpidrEl0 = serial.tpidrEl0 := by
    change (CPUProjection out).tpidrEl0 = (CPUProjection serial).tpidrEl0
    exact congrArg Arm64.State.tpidrEl0 cpu.symm
  refine ⟨?_, (same .x0).trans result.status, (congrArg Arm64.State.pc cpu).symm.trans result.returns,
    (congrArg Arm64.State.status cpu).symm.trans result.running,
    ⟨saved, stack, vregs.trans modeled.vectors, fpsr.trans modeled.fpsr, tp.trans modeled.threadPointer⟩, ?_⟩
  · trans readBytes serial.mem (destination call.cpu) 64
    · apply Vector.ext
      intro i hi
      have belongs := caller_region_contains_offset _ call.outputExtent i hi
      have keep := cells _ (.inr (.inr belongs))
      change serial.mem.cells (destination call.cpu + BitVec.ofNat 64 i) =
        out.mem.cells (destination call.cpu + BitVec.ofNat 64 i) at keep
      simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, keep]
    · exact result.output
  · intro p held outsideFrame outsideOutput
    exact (cells p held).symm.trans (result.exterior p
      (caller_outside_delta _ call.frameExtent p outsideFrame)
      (caller_outside_delta _ call.outputExtent p outsideOutput))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6100000 in
private theorem scheduled_block {base : Address} (call : BlockInvocation base) (env : call.Environment) :
    ∃ out obs, Replay base call.cpu blockPath obs (runBlock call.cpu) ∧
      ScheduledExecution base env 0 call.cpu obs out ∧ obs.length ≤ 1052 ∧ NativeBlockResult call out ∧
      ∀ e ∈ obs, CallAccess (blockScope base call.cpu) (observedAccessEvent e) := by
  obtain ⟨obs, replay⟩ := block_replay_prefix call.cpu call.entry call.pc call.code
  have result := block_serial call.cpu call.entry
  have allowed := permitted_list_is_local _ block_path_permitted
  have owned := block_owned call replay
  obtain ⟨out, actual, cpu, cells⟩ :=
    replay.scheduled_with_accesses allowed env owned 0 call.cpu rfl (fun _ _ => rfl)
  exact ⟨out, obs, replay, actual, (replay.event_count.trans block_path_bound).le,
    native_result call (runBlock call.cpu) out result (replay.keeps_context block_path_permitted) cpu cells, owned⟩

/-- The framed path records FPCR separately from the pinned scalar CPU model. -/
inductive FramedBlockSchedule (base : Address) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (hardware : Arm64.Instr → FramedState → FramedState → Prop)
    (ambient : Nat → FramedState → FramedState) :
    Nat → FramedState → List InstructionObservation → FramedState → Prop where
  | nil (tick) (state) : FramedBlockSchedule base env hardware ambient tick state [] state
  | step {tick before next out rest instruction}
      (project : (ambient tick before).cpu = env.advance tick before.cpu)
      (running : (ambient tick before).cpu.status = .Running)
      (allowed : localInstruction instruction = true)
      (fetch : (program base).fetchMem (ambient tick before).cpu.mem (ambient tick before).cpu.pc = some instruction)
      (effect : hardware instruction (ambient tick before) next)
      (modeled : next.cpu = execute instruction (ambient tick before).cpu)
      (tail : FramedBlockSchedule base env hardware ambient (tick + 1) next rest out) :
      FramedBlockSchedule base env hardware ambient tick before
        (instructionObservation instruction (ambient tick before).cpu :: rest) out

theorem FramedBlockSchedule.preservesFPCR {base : Address} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {hardware ambient tick before trace out}
    (run : FramedBlockSchedule base env hardware ambient tick before trace out)
    (scalar : ∀ op s t, localInstruction op = true → hardware op s t → t.fpcr = s.fpcr)
    (restored : ∀ n s, (ambient n s).fpcr = s.fpcr) :
    out.fpcr = before.fpcr := by
  induction run with
  | nil => rfl
  | @step n s next out rest op _ _ allowed _ effect _ _ ih =>
    exact ih.trans ((scalar op _ _ allowed effect).trans (restored n s))

private theorem ScheduledExecution.blockFramed {base : Address} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick before events out}
    (run : ScheduledExecution base env tick before events out) (fpcr : BitVec 32) :
    FramedBlockSchedule base env blockFramedStep (blockFramedAmbient env) tick ⟨before, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running fetched _ _ _ ih => exact .step rfl running allowed fetched rfl rfl ih

def blockSpecification : BorrowedNative where
  State := FramedState
  Event := InstructionObservation
  Call := BlockInvocation
  Environment := BlockInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => blockScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result call out := NativeBlockResult call out.cpu ∧ out.fpcr = call.fpcr
  stepBound := fun _ => 1052
  scheduled := fun {base} call env events out =>
    ScheduledExecution base env 0 call.cpu events out.cpu ∧
    FramedBlockSchedule base env blockFramedStep (blockFramedAmbient env) 0 ⟨call.cpu, call.fpcr⟩ events out
  costed := fun {base} call env _ events out cost =>
    ScheduledExecution base env 0 call.cpu events out.cpu ∧
    FramedBlockSchedule base env blockFramedStep (blockFramedAmbient env) 0 ⟨call.cpu, call.fpcr⟩ events out ∧
    cost = events.length
  samePublic a b := SameBlockAddresses a.cpu b.cpu

namespace chacha20_block

def requirements : Stateless.Requirements := blockSpecification.requirements

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem equal : Stateless.Equal requirements := by
  refine blockSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled_block call env
    exact ⟨⟨out, call.fpcr⟩, events, ⟨native, native.blockFramed call.fpcr⟩, bound, ⟨result, rfl⟩, fun e he access ha =>
      (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, obsA, serialA, actualA, _, _, _⟩ := scheduled_block a envA
    obtain ⟨outB, obsB, serialB, actualB, _, _, _⟩ := scheduled_block b envB
    have sameTrace := block_public_trace_prefix a.cpu b.cpu a.entry b.entry same a.pc b.pc a.code serialA serialB
    rw [← sameTrace] at actualB
    exact ⟨⟨outA, a.fpcr⟩, ⟨outB, b.fpcr⟩, obsA, obsA.length,
      ⟨actualA, actualA.blockFramed a.fpcr, rfl⟩, ⟨actualB, actualB.blockFramed b.fpcr, rfl⟩⟩
  · intro base call env profile events out cost h
    exact ⟨h.1, h.2.1⟩

end chacha20_block
end Crypto.ChaCha20.ARM64
