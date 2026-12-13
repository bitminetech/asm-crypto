import Proofs.Poly1305.BlocksPermissionView
import Proofs.Poly1305.ARM64MacFinish
import Proofs.Poly1305.ARM64LinkedABI
import Proofs.HMACSHA256.BorrowedNative
import Proofs.ARM64.ImportedScheduledGuarantees

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ChaCha20 (readBytes)
open EthLib.Cryptography.ChaCha20Poly1305 (poly1305)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private noncomputable def MacInvocation.proofView {base : Word} (call : MacInvocation base) :
    MacInvocation base where
  cpu := {call.cpu with mem := blocksPermissionView (macScope base call.cpu call.message) call.cpu.mem}
  pc := call.pc
  code r member := by
    have source := call.code r member
    unfold Arm64.Program.CodeLoaded at source ⊢
    obtain ⟨aligned, valid, bytes⟩ := source
    refine ⟨aligned, valid, fun i hi => ?_⟩
    obtain ⟨value, rx, lazy⟩ := bytes i hi
    have size : (r.program base).code.length = (linkedRegion base r).bytes := by
      cases r <;> rfl
    have owned : (macScope base call.cpu call.message).protected _ :=
      .inl (.inr (.inr (.inr ⟨r, member, caller_region_contains_offset _ (call.codeExtent r member) i (size ▸ hi)⟩)))
    have grant := blocksView_permission owned rx
    exact ⟨(blocksView_read8 _ _ _).trans value, grant.1, grant.2.trans lazy⟩
  codeExtent := call.codeExtent
  fpcr := call.fpcr
  running := call.running
  stackAligned := call.stackAligned
  linkAligned := call.linkAligned
  keyAligned := call.keyAligned
  tagAligned := call.tagAligned
  messageAligned := call.messageAligned
  key := call.key
  message := call.message
  keyBytes := by
    rw [← call.keyBytes]
    apply Vector.ext
    intro i hi
    simp only [readBytes, Vector.getElem_ofFn, blocksView_read8]
    rfl
  layout := call.layout
  encoded :=
    ⟨(blocksView_read64 _ _ _).trans call.encoded.size,
      (blocksView_read64 _ _ _).trans call.encoded.offset,
      (blocksView_read64 _ _ _).trans call.encoded.count,
      fun i => (blocksView_read8 _ _ _).trans (call.encoded.bytes i)⟩
  keyExtent := call.keyExtent
  tagExtent := call.tagExtent
  stackExtent := call.stackExtent
  messageCapacity := call.messageCapacity
  messageCapacityValid := call.messageCapacityValid
  messageFits := call.messageFits
  stackKey := call.stackKey
  stackTag := call.stackTag
  stackCapacity := call.stackCapacity
  tagCapacity := call.tagCapacity
  tagKey := call.tagKey
  stackCode := call.stackCode
  tagCode := call.tagCode
  keyRead p h := blocksView_read _ _ p (.inl (.inl h)) (call.keyRead p h)
  headerRead p h := blocksView_read _ _ p (.inl (.inr (.inl h))) (call.headerRead p h)
  payloadRead p h := blocksView_read _ _ p (.inl (.inr (.inr (.inl h)))) (call.payloadRead p h)
  stackRead p h := blocksView_read _ _ p (.inr (.inl h)) (call.stackRead p h)
  stackWrite p h := blocksView_write _ _ p (.inl h) (call.stackWrite p h)
  tagWrite p h := blocksView_write _ _ p (.inr h) (call.tagWrite p h)

private theorem mac_owned {base : Word} (call : MacInvocation base) {events}
    (model : MacTrace base call.traceInput events) :
    ∀ e ∈ events, CallAccess (macScope base call.cpu call.message) (observedAccessEvent e) := by
  obtain ⟨_, other, run, _, _, trace⟩ := run_mac call.proofView
  have scope : macScope base call.proofView.cpu call.proofView.message = macScope base call.cpu call.message := rfl
  have sameArgs : call.proofView.traceInput = call.traceInput := rfl
  rw [sameArgs] at trace
  rw [model.determined trace, ← scope]
  exact run.borrowed_accesses (by rw [scope]; exact blocksView_arm)

def macStepBound {base : Word} (call : MacInvocation base) : Nat :=
  1626 + 90 * macFullLength call.message.bytes.size

structure MacResult {base : Word} (call : MacInvocation base) (out : Arm64.State) : Prop where
  returns : out.pc = call.cpu.readReg64 .lr
  running : out.status = .Running
  status : out.readReg64 .x0 = 0#64
  abi : ModeledCPUABI call.cpu out
  tag : readBytes out.mem (macTagRegion call.cpu).base 16 = poly1305 call.key call.message.bytes
  unchanged : ∀ p, (macScope base call.cpu call.message).protected p →
    ¬(macStackRegion call.cpu).Contains p → ¬(macTagRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6600000 in
private theorem scheduled_mac {base : Word} (call : MacInvocation base) (env : call.Environment) :
    ∃ out trace, LinkedSchedule base env 0 call.cpu trace out ∧ trace.length ≤ macStepBound call ∧
      MacResult call out ∧ MacTrace base call.traceInput trace ∧
      ∀ e ∈ trace, CallAccess (macScope base call.cpu call.message) (observedAccessEvent e) := by
  obtain ⟨finished, trace, run, bound, result, model⟩ := run_mac call
  obtain ⟨out, actual, cpu, cells⟩ := run.scheduled_with_accesses env (mac_owned call model) 0 call.cpu rfl (fun _ _ => rfl)
  have preserved := modeled_abi_from_saved run.abi_fields result.stack result.restored
  have tagMemory : readBytes out.mem (macTagRegion call.cpu).base 16 =
      readBytes finished.mem (macTagRegion call.cpu).base 16 := by
    apply Vector.ext
    intro i inside
    simp only [readBytes, Vector.getElem_ofFn]
    change UInt8.ofBitVec (out.mem.read8 ((macTagRegion call.cpu).base + BitVec.ofNat 64 i)) =
      UInt8.ofBitVec (finished.mem.read8 ((macTagRegion call.cpu).base + BitVec.ofNat 64 i))
    have owned := caller_region_contains_offset _ call.tagExtent i inside
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (cells _ (.inr (.inr owned))).symm)
  have status : finished.readReg64 .x0 = out.readReg64 .x0 := by
    simpa only [projection_read64] using congrArg (fun s : Arm64.State => s.readReg64 .x0) cpu
  refine ⟨out, trace, actual, bound, ⟨(congrArg Arm64.State.pc cpu).symm.trans result.returns,
    (congrArg Arm64.State.status cpu).symm.trans result.running, ?_,
    modeled_abi_of_projection _ _ _ _ rfl cpu preserved, tagMemory.trans result.tag, ?_⟩,
    model, mac_owned call model⟩
  · exact status.symm.trans result.status
  · intro p owned stack tag
    exact (cells p owned).symm.trans (result.frame p
      (caller_outside_delta _ call.tagExtent p tag) (caller_outside_delta _ call.stackExtent p stack))

/-- Lift the exact linked CPU schedule to physical FPCR without selecting an initial value. -/
inductive FramedMacSchedule (base : Word) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (hardware : Arm64.Instr → FramedState → FramedState → Prop)
    (ambient : Nat → FramedState → FramedState) :
    Nat → FramedState → List InstructionObservation → FramedState → Prop where
  | nil (tick) (state) : FramedMacSchedule base env hardware ambient tick state [] state
  | step {tick before next out rest op} {routine : LinkedRoutine}
      (project : (ambient tick before).cpu = env.advance tick before.cpu)
      (admitted : LinkedOperation op)
      (running : (ambient tick before).cpu.status = .Running)
      (site : (routine.program base).fetch (ambient tick before).cpu.pc = some op)
      (fetched : (routine.program base).fetchMem (ambient tick before).cpu.mem (ambient tick before).cpu.pc = some op)
      (effect : hardware op (ambient tick before) next)
      (modeled : next.cpu = Arm64.execInstWithSvc Arm64.noSyscalls op (ambient tick before).cpu)
      (tail : FramedMacSchedule base env hardware ambient (tick + 1) next rest out) :
      FramedMacSchedule base env hardware ambient tick before
        (instructionObservation op (ambient tick before).cpu :: rest) out

theorem mac_preservesFPCR {base scope} {env : BorrowEnvironment scope (fun _ => True)}
    {hardware ambient tick before trace out}
    (run : FramedMacSchedule base env hardware ambient tick before trace out)
    (scalar : ∀ op s t, LinkedOperation op → hardware op s t → t.fpcr = s.fpcr)
    (restored : ∀ n s, (ambient n s).fpcr = s.fpcr) :
    out.fpcr = before.fpcr := by
  induction run with
  | nil => rfl
  | @step n s next out rest op routine _ allowed _ _ _ effect _ _ ih =>
    exact ih.trans ((scalar op _ _ allowed effect).trans (restored n s))

theorem LinkedSchedule.macFramed {base scope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick before trace out} (run : LinkedSchedule base env tick before trace out) (fpcr : BitVec 32) :
    FramedMacSchedule base env initFramedStep (initFramedAmbient env) tick ⟨before, fpcr⟩ trace ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running site fetched _ _ _ ih => exact .step rfl allowed running site fetched rfl rfl ih

def macSpecification : BorrowedNative where
  State := FramedState
  Event := InstructionObservation
  Call := MacInvocation
  Environment := MacInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => macScope base call.cpu call.message
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result call out := MacResult call out.cpu ∧ out.fpcr = call.fpcr
  stepBound := macStepBound
  scheduled := fun {base} call env trace out =>
    LinkedSchedule base env 0 call.cpu trace out.cpu ∧
    FramedMacSchedule base env initFramedStep (initFramedAmbient env) 0 ⟨call.cpu, call.fpcr⟩ trace out
  costed := fun {base} call env _ trace out cost =>
    LinkedSchedule base env 0 call.cpu trace out.cpu ∧
    FramedMacSchedule base env initFramedStep (initFramedAmbient env) 0 ⟨call.cpu, call.fpcr⟩ trace out ∧ cost = trace.length
  samePublic a b := a.traceInput = b.traceInput

namespace poly1305_mac

def requirements : Stateless.Requirements := macSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine macSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, trace, native, bound, result, _, allowed⟩ := scheduled_mac call env
    exact ⟨⟨out, call.fpcr⟩, trace, ⟨native, native.macFramed call.fpcr⟩, bound, ⟨result, rfl⟩, fun e he access ha =>
      (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base left right envLeft envRight same _
    obtain ⟨a, trA, execA, _, _, modelA, _⟩ := scheduled_mac left envLeft
    obtain ⟨b, trB, execB, _, _, modelB, _⟩ := scheduled_mac right envRight
    have publicArgs : left.traceInput = right.traceInput := same
    rw [← publicArgs] at modelB
    rw [← modelA.determined modelB] at execB
    exact ⟨⟨a, left.fpcr⟩, ⟨b, right.fpcr⟩, trA, trA.length,
      ⟨execA, execA.macFramed left.fpcr, rfl⟩, ⟨execB, execB.macFramed right.fpcr, rfl⟩⟩
  · intro base call env _ trace out cost native
    exact ⟨native.1, native.2.1⟩

end poly1305_mac
end Crypto.Poly1305.ARM64
