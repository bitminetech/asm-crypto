import Proofs.ChaCha20.ARM64XorEqual
import Proofs.ChaCha20.ARM64XorPrefix

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative copy_offset_distance)
open Crypto.Poly1305 (blocksPermissionView blocksView_read8 blocksView_read64 blocksView_permission blocksView_read blocksView_write blocksView_arm)

def xorCounterRegion (s : Arm64.State) : Region := ⟨xorCounterAddress s, 4⟩
def xorCountRegion (s : Arm64.State) : Region := ⟨xorCountAddress s, 8⟩

def xorBufferScope (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (xorCounterRegion s).Contains p ∨ (xorCountRegion s).Contains p ∨
    (xorScope base (xorBufferState s)).shared p
  exclusive := (xorScope base (xorBufferState s)).exclusive

structure XorBufferCall (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = atByte base xorOffset
  code : (program base).CodeLoaded cpu.mem
  fpcr : BitVec 32
  aligned : ∀ r ∈ ([.x0, .x1, .x2, .x3, .x4, .x5] : List Arm64.Reg), (cpu.readReg64 r).toNat % 8 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  counterExtent : (xorCounterRegion cpu).Valid
  countExtent : (xorCountRegion cpu).Valid
  imageExtent : (linkedRegion base).Valid
  counterRead : ∀ p, (xorCounterRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  countRead : ∀ p, (xorCountRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  separation : ∀ p, (xorBufferScope base cpu).exclusive p → ¬(xorBufferScope base cpu).shared p
  body : XorResources (xorBufferState cpu)

def XorBufferCall.Environment {base : Address} (c : XorBufferCall base) :=
  BorrowEnvironment (xorBufferScope base c.cpu) (fun _ => True)

private theorem body_protected {base : Address} {s : Arm64.State} {p : Address}
    (held : (xorScope base (xorBufferState s)).protected p) : (xorBufferScope base s).protected p :=
  held.elim (fun h => .inl (.inr (.inr h))) Or.inr

private theorem prefix_data_read {base : Address} (c : XorBufferCall base) :
    c.cpu.mem.canRead (xorCounterAddress c.cpu) 4 = true ∧
    c.cpu.mem.canRead (xorCountAddress c.cpu) 8 = true := by
  exact ⟨by simpa [xorCounterRegion] using caller_region_read _ _ c.counterExtent c.counterRead 0 4 (by change 0 + 4 ≤ 4; decide),
    by simpa [xorCountRegion] using caller_region_read _ _ c.countExtent c.countRead 0 8 (by change 0 + 8 ≤ 8; decide)⟩

private theorem buffer_outside {base : Address} (c : XorBufferCall base) (r : Region)
    (extent : r.Valid) (shared : ∀ p, r.Contains p → (xorBufferScope base c.cpu).shared p) :
    inputDisjoint c.cpu r.base r.bytes := by
  intro i hi
  let p := atByte r.base i
  have apart : ¬ (xorFrameRegion (xorBufferState c.cpu)).Contains p :=
    fun frame => c.separation p (.inl frame) (shared p (caller_region_contains_offset _ extent i hi))
  have far := caller_outside_delta _ c.body.frameExtent p apart
  change 208 ≤ (p - (c.cpu.sp - 208#64)).toNat at far
  have frame : wrapperFrame c.cpu = c.cpu.sp - 208#64 + 112#64 := by
    unfold wrapperFrame
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  change 96 ≤ (p - wrapperFrame c.cpu).toNat
  rw [frame, copy_offset_distance _ _ 112 (by omega)]
  omega

theorem XorBufferCall.linkedEntry {base : Address} (c : XorBufferCall base) : XorLinkedEntry c.cpu :=
  ⟨c.body.entry, (prefix_data_read c).1, (prefix_data_read c).2,
    buffer_outside c _ c.counterExtent (fun _ h => .inl h),
    buffer_outside c _ c.countExtent (fun _ h => .inr (.inl h))⟩

private noncomputable def viewCpu {base : Address} (c : XorBufferCall base) : Arm64.State :=
  {c.cpu with mem := blocksPermissionView (xorBufferScope base c.cpu) c.cpu.mem}

private theorem view_normalized {base : Address} (c : XorBufferCall base) :
    xorBufferState (viewCpu c) = {xorBufferState c.cpu with mem := (viewCpu c).mem} := by
  have counter : (viewCpu c).mem.read32 (xorCounterAddress c.cpu) =
      c.cpu.mem.read32 (xorCounterAddress c.cpu) := by
    simp only [viewCpu, Arm64.Memory.read32, blocksView_read8]
  have count : (viewCpu c).mem.read64 (xorCountAddress c.cpu) =
      c.cpu.mem.read64 (xorCountAddress c.cpu) := blocksView_read64 _ _ _
  have counterAddress : xorCounterAddress (viewCpu c) = xorCounterAddress c.cpu := rfl
  have countAddress : xorCountAddress (viewCpu c) = xorCountAddress c.cpu := rfl
  unfold xorBufferState
  rw [counterAddress, countAddress, counter, count]
  rfl

private theorem view_scope {base : Address} (c : XorBufferCall base) :
    xorBufferScope base (viewCpu c) = xorBufferScope base c.cpu := by
  unfold xorBufferScope
  rw [view_normalized]
  rfl

private theorem view_code {base : Address} (c : XorBufferCall base) :
    (program base).CodeLoaded (viewCpu c).mem := by
  have code := c.code
  unfold Arm64.Program.CodeLoaded at code ⊢
  obtain ⟨aligned, valid, bytes⟩ := code
  refine ⟨aligned, valid, fun i hi => ?_⟩
  obtain ⟨value, rx, lazy⟩ := bytes i hi
  have size : (program base).code.length = (linkedRegion base).bytes := by
    change (program 0#64).code.length = (linkedRegion 0#64).bytes
    decide +kernel
  have held : (xorScope base (xorBufferState c.cpu)).protected _ :=
    .inl (.inr (.inr (.inr (caller_region_contains_offset _ c.imageExtent i (size ▸ hi)))))
  have grant := blocksView_permission (body_protected held) rx
  exact ⟨(blocksView_read8 _ _ _).trans value, grant.1, grant.2.trans lazy⟩

private theorem view_resources {base : Address} (c : XorBufferCall base) :
    XorResources (xorBufferState (viewCpu c)) := by
  rw [view_normalized]
  exact {
  keyRead p h := blocksView_read _ _ p (.inl (.inr (.inr (.inl h)))) (c.body.keyRead p h)
  nonceRead p h := blocksView_read _ _ p (.inl (.inr (.inr (.inr (.inl h))))) (c.body.nonceRead p h)
  inputRead p h := blocksView_read _ _ p (.inl (.inr (.inr (.inr (.inr (.inl h)))))) (c.body.inputRead p h)
  frameRead p h := blocksView_read _ _ p (.inr (.inl h)) (c.body.frameRead p h)
  frameWrite p h := blocksView_write _ _ p (.inl h) (c.body.frameWrite p h)
  outputWrite p h := blocksView_write _ _ p (.inr h) (c.body.outputWrite p h)
  __ := c.body }

private noncomputable def viewCall {base : Address} (c : XorBufferCall base) : XorBufferCall base where
  cpu := viewCpu c
  code := view_code c
  counterRead p h := blocksView_read _ _ p (.inl (.inl h)) (c.counterRead p h)
  countRead p h := blocksView_read _ _ p (.inl (.inr (.inl h))) (c.countRead p h)
  body := view_resources c
  separation := by rw [view_scope]; exact c.separation
  __ := c

attribute [local irreducible] runXor

private theorem whole_owned {base : Address} (c : XorBufferCall base) {events}
    (body : Replay base c.cpu (xorWholePath c.cpu) events (runXor (xorBufferState c.cpu))) :
    ∀ e ∈ events, CallAccess (xorBufferScope base c.cpu) (observedAccessEvent e) := by
  let view := viewCall c
  obtain ⟨other, proof⟩ := xor_whole_replay view.cpu view.pc view.code view.linkedEntry
  have same : SameXorBuffers c.cpu view.cpu := by
    refine ⟨rfl, rfl, rfl, ?_⟩
    change SameXorInputs (xorBufferState c.cpu) (xorBufferState (viewCpu c))
    rw [view_normalized]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [xor_whole_public_trace same c.pc c.code view.code c.linkedEntry view.linkedEntry body proof]
  exact proof.borrowed_accesses (xor_whole_allowed view.cpu)
    (show Crypto.HMACSHA256.ARM64.ScopedPermissions (xorBufferScope base c.cpu) view.cpu.mem from blocksView_arm)

def xorWholeRun (s : Arm64.State) : Arm64.State := runXor (xorBufferState s)

theorem xor_buffer_serial_frame {base : Address} (c : XorBufferCall base) (p : Address)
    (frame : ¬(xorFrameRegion (xorBufferState c.cpu)).Contains p)
    (target : ¬(xorOutputRegion (xorBufferState c.cpu)).Contains p) :
    (xorWholeRun c.cpu).mem.cells p = c.cpu.mem.cells p := by
  let ready := xorBufferState c.cpu
  have geometry := setup_values ready
  apply xor_exterior ready c.body.entry p (caller_outside_delta _ c.body.frameExtent p frame)
  rw [remainingBytes, geometry.2.2.2.2.2.1, geometry.2.2.2.2.2.2]
  exact caller_outside_delta _ c.body.outputExtent p target

structure XorBufferResult {base : Address} (c : XorBufferCall base) (out : Arm64.State) : Prop where
  output : Crypto.Reference.chacha20Xor (readBytes c.cpu.mem (c.cpu.readReg64 .x0) 32)
    (UInt32.ofBitVec (c.cpu.mem.read32 (xorCounterAddress c.cpu)))
    (readBytes c.cpu.mem (c.cpu.readReg64 .x1) 12)
    (memoryBuffer c.cpu.mem (c.cpu.readReg64 .x3) (c.cpu.mem.read64 (xorCountAddress c.cpu)).toNat) =
      .ok (memoryBuffer out.mem (c.cpu.readReg64 .x5) (c.cpu.mem.read64 (xorCountAddress c.cpu)).toNat)
  returns : out.pc = c.cpu.readReg64 .lr
  stackAndRegisters : ModeledCPUABI c.cpu out
  running : out.status = .Running
  status : out.readReg64 .x0 = 0#64
  readonly : ∀ p, (xorBufferScope base c.cpu).shared p → out.mem.cells p = c.cpu.mem.cells p

theorem xor_buffer_registers (s : Arm64.State) :
    (xorBufferState s).readReg64 .x0 = s.readReg64 .x0 ∧ (xorBufferState s).readReg64 .x1 = s.readReg64 .x1 ∧
    (xorBufferState s).readReg32 .x2 = s.mem.read32 (xorCounterAddress s) ∧
    (xorBufferState s).readReg64 .x3 = s.readReg64 .x3 ∧ (xorBufferState s).readReg64 .x4 = s.readReg64 .x5 ∧
    (xorBufferState s).readReg64 .x5 = s.mem.read64 (xorCountAddress s) ∧
    (xorBufferState s).readReg64 .lr = s.readReg64 .lr := by
  simp (config := {decide := true}) [xorBufferState, Arm64.State.readReg64, Arm64.State.readReg32,
    Arm64.State.writeReg64, Arm64.State.writeReg32, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.lr, BitVec.truncate_eq_setWidth]

theorem xor_buffer_input_abi (s : Arm64.State) : ModeledCPUABI s (xorBufferState s) := by
  apply modeled_cpu_abi
  · rfl
  · funext i
    have safe : ∀ i : Fin 13, let r := BitVec.ofNat 5 (18 + i.val)
        r ≠ 2#5 ∧ r ≠ 9#5 ∧ r ≠ 4#5 ∧ r ≠ 5#5 := by decide +kernel
    obtain ⟨a, b, c, d⟩ := safe i
    simp only [nonvolatile, xorBufferState, reg_set_pc, Arm64.State.writeReg32]
    simp (disch := assumption) [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
    simp only [a, b, c, d, if_false]
  · rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
private theorem xor_transport_result {base : Address} (c : XorBufferCall base) (serial out : Arm64.State)
    (result : XorResult (xorBufferState c.cpu) serial)
    (reference : let ready := xorBufferState c.cpu
      Crypto.Reference.chacha20Xor (readBytes ready.mem (ready.readReg64 .x0) 32)
        (UInt32.ofBitVec (ready.readReg32 .x2)) (readBytes ready.mem (ready.readReg64 .x1) 12)
        (memoryBuffer ready.mem (ready.readReg64 .x3) (ready.readReg64 .x5).toNat) =
      .ok (memoryBuffer serial.mem (xorOutputRegion ready).base (xorOutputRegion ready).bytes))
    (keep : ∀ p, (xorBufferScope base c.cpu).shared p → serial.mem.cells p = c.cpu.mem.cells p)
    (regs : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (xorBufferScope base c.cpu).protected serial.mem out.mem)
    (abi : ModeledCPUABI c.cpu serial) : XorBufferResult c out := by
  let ready := xorBufferState c.cpu
  obtain ⟨r0, r1, r2, r3, r4, r5, lr⟩ := xor_buffer_registers c.cpu
  have frame : out.sp = c.cpu.sp := (congrArg Arm64.State.sp regs).symm.trans result.stack
  have recover (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun x : Arm64.State => x.readReg64 r) regs.symm
  have outputEq : readBytes serial.mem (xorOutputRegion ready).base (xorOutputRegion ready).bytes =
      readBytes out.mem (xorOutputRegion ready).base (xorOutputRegion ready).bytes := by
    apply Vector.ext
    intro i hi
    have same := cells _ (.inr (.inr (caller_region_contains_offset _ c.body.outputExtent i hi)))
    change serial.mem.cells ((xorOutputRegion ready).base + BitVec.ofNat 64 i) =
      out.mem.cells ((xorOutputRegion ready).base + BitVec.ofNat 64 i) at same
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, same]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change _ = Except.ok (memoryBuffer serial.mem (xorOutputRegion ready).base (xorOutputRegion ready).bytes) at reference
    unfold memoryBuffer at reference ⊢
    rw [outputEq] at reference
    simpa only [xorOutputRegion, ready, r0, r1, r2, r3, r4, r5] using reference
  · exact (congrArg Arm64.State.pc regs).symm.trans (result.returns.trans lr)
  · refine ⟨?_, frame, ?_, ?_, ?_⟩
    · have same : nonvolatile out = nonvolatile serial := funext (fun _ => recover _)
      exact same.trans abi.nonvolatile
    · exact (congrArg Arm64.State.vregs regs).symm.trans abi.vectors
    · exact (congrArg Arm64.State.fpsr regs).symm.trans abi.fpsr
    · exact (congrArg Arm64.State.tpidrEl0 regs).symm.trans abi.threadPointer
  · exact (congrArg Arm64.State.status regs).symm.trans result.status
  · exact (recover .x0).trans result.abiStatus
  · intro p held
    exact (cells p (.inl held)).symm.trans (keep p held)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem xor_buffer_schedule {base : Address} (c : XorBufferCall base) (env : c.Environment) :
    ∃ out events, Replay base c.cpu (xorWholePath c.cpu) events (xorWholeRun c.cpu) ∧
      ScheduledExecution base env 0 c.cpu events out ∧ XorBufferResult c out ∧
      events.length ≤ 28 + 1515 * (((c.cpu.mem.read64 (xorCountAddress c.cpu)).toNat + 63) / 64) ∧
      (∀ e ∈ events, CallAccess (xorBufferScope base c.cpu) (observedAccessEvent e)) := by
  obtain ⟨events, replay⟩ := xor_whole_replay c.cpu c.pc c.code c.linkedEntry
  have allowed := xor_whole_allowed c.cpu
  have owned := whole_owned c replay
  obtain ⟨out, actual, regs, cells⟩ := replay.scheduled_with_accesses allowed env owned 0 c.cpu rfl (fun _ _ => rfl)
  let ready := xorBufferState c.cpu
  have abi : ModeledCPUABI c.cpu (xorWholeRun c.cpu) :=
    xor_linked_abi (raw := c.cpu) (s := ready) replay (xor_serial ready c.body.entry) (xor_buffer_input_abi c.cpu)
  have r5 := (xor_buffer_registers c.cpu).2.2.2.2.2.1
  have geometry := (setup_values ready).2.2.2.2.2.2
  have readCount : remainingBytes (streamSetup ready) = (c.cpu.mem.read64 (xorCountAddress c.cpu)).toNat :=
    (congrArg BitVec.toNat geometry).trans (congrArg BitVec.toNat r5)
  have stepBound : events.length ≤ 28 + 1515 * (((c.cpu.mem.read64 (xorCountAddress c.cpu)).toNat + 63) / 64) := by
    calc
      events.length = (xorWholePath c.cpu).length := replay.event_count
      _ ≤ _ := by rw [← readCount]; exact xor_whole_bound c.cpu
  obtain ⟨key, nonce, source⟩ := c.body.inputs_away
  have reference := xor_reference ready c.body.entry key nonce source
  have keep : ∀ p, (xorBufferScope base c.cpu).shared p → (xorWholeRun c.cpu).mem.cells p = c.cpu.mem.cells p := by
    intro p held
    exact xor_buffer_serial_frame c p
      (fun h => c.separation p (.inl h) held) (fun h => c.separation p (.inr h) held)
  have output := xor_transport_result c (xorWholeRun c.cpu) out
    (xor_serial ready c.body.entry) reference keep regs cells abi
  exact ⟨out, events, replay, actual, output, stepBound, owned⟩

private theorem ScheduledExecution.xor_framed {base : Address} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick before events out}
    (run : ScheduledExecution base env tick before events out) (fpcr : BitVec 32) :
    FramedBlockSchedule base env blockFramedStep (blockFramedAmbient env) tick ⟨before, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running fetched _ _ _ ih => exact .step rfl running allowed fetched rfl rfl ih

def xorBufferSpecification : BorrowedNative where
  State := FramedState
  Event := InstructionObservation
  Call := XorBufferCall
  Environment := XorBufferCall.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => xorBufferScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result c out := XorBufferResult c out.cpu ∧ out.fpcr = c.fpcr
  stepBound c := 28 + 1515 * (((c.cpu.mem.read64 (xorCountAddress c.cpu)).toNat + 63) / 64)
  scheduled := fun {base} c env events out => ScheduledExecution base env 0 c.cpu events out.cpu ∧
    FramedBlockSchedule base env blockFramedStep (blockFramedAmbient env) 0 ⟨c.cpu, c.fpcr⟩ events out
  costed := fun {base} c env _ events out cost => ScheduledExecution base env 0 c.cpu events out.cpu ∧
    FramedBlockSchedule base env blockFramedStep (blockFramedAmbient env) 0 ⟨c.cpu, c.fpcr⟩ events out ∧ cost = events.length
  samePublic a b := SameXorBuffers a.cpu b.cpu

namespace chacha20_xor

def requirements : Stateless.Requirements := xorBufferSpecification.requirements

set_option maxRecDepth 8192 in
theorem equal : Stateless.Equal requirements := by
  refine xorBufferSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, _, actual, result, bound, owned⟩ := xor_buffer_schedule c env
    exact ⟨⟨out, c.fpcr⟩, events, ⟨actual, actual.xor_framed c.fpcr⟩, bound, ⟨result, rfl⟩,
      fun e h a ha => (List.mem_singleton.mp ha).symm ▸ owned e h⟩
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, bodyA, actA, _, _, _⟩ := xor_buffer_schedule a envA
    obtain ⟨outB, obsB, bodyB, actB, _, _, _⟩ := xor_buffer_schedule b envB
    have obs := xor_whole_public_trace same a.pc a.code b.code a.linkedEntry b.linkedEntry bodyA bodyB
    rw [← obs] at actB
    exact ⟨⟨outA, a.fpcr⟩, ⟨outB, b.fpcr⟩, obsA, obsA.length,
      ⟨actA, actA.xor_framed a.fpcr, rfl⟩, ⟨actB, actB.xor_framed b.fpcr, rfl⟩⟩
  · intro base c env profile events out cost h
    exact ⟨h.1, h.2.1⟩

end chacha20_xor
end Crypto.ChaCha20.ARM64
