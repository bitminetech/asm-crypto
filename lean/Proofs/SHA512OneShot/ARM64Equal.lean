import Proofs.SHA512OneShot.ARM64CallerDigestTrace
import Proofs.SHA512OneShot.ARM64CallerWrapperFrame
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (InstructionObservation CPUProjection SameCellsOn BorrowEnvironment
  observedAccessEvent projection_read64 read8_of_cell caller_region_contains_offset runDecoded)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister restoreState restoreRegs)
open Crypto.Poly1305.ARM64 (leave_caller releaseLocals)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (messageBlocks sha512)
open Crypto.SHA512Block.ARM64 (SeedRoutine SeedFrameReturn)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay LinkedSchedule)

def Invocation.env {base : Word} (call : Invocation base) :=
  BorrowEnvironment call.memory.scope (fun _ => True)

structure Invocation.PubliclyAgrees {base : Word} (a b : Invocation base) : Prop where
  stack : a.view.sp = b.view.sp
  descriptor : a.view.readReg64 .x0 = b.view.readReg64 .x0
  output : a.view.readReg64 .x1 = b.view.readReg64 .x1
  returnPC : a.view.readReg64 .lr = b.view.readReg64 .lr
  extent : a.extent = b.extent
  offset : a.message.offset = b.message.offset
  length : a.message.bytes.size = b.message.bytes.size

structure UniformReplay {base : Word} (a b : Invocation base) (events : List InstructionObservation) : Prop where
  sameA : LinkedReplay a.view events a.returned
  sameB : LinkedReplay b.view events b.returned
  steps : events.length ≤ 16000 * (messageBlocks a.message.bytes.data).length + 35200

set_option maxRecDepth 8192 in
theorem caller_uniform {base : Word} {a b : Invocation base} (same : a.PubliclyAgrees b) :
    ∃ events, UniformReplay a b events := by
  obtain ⟨_, serialA, serialB, budget⟩ := callerFinalized_trace a b same.stack same.descriptor same.output same.offset same.length
  have pc (call : Invocation base) : call.finalized.pc = base + BitVec.ofNat 64 (SeedRoutine.wrapper.restoreOffset - 4) :=
    ((callerFinalReturn call).returns.trans (callerFinalizeSite call).entryLink)
  obtain ⟨_, tailA, tailB, tailCount⟩ := statusRestore_trace .wrapper (callerWrapperFrame a) (callerWrapperFrame b)
    (pc a) (pc b) (serialA.keepsCode (wrapperProgram_loaded a)) (serialB.keepsCode (wrapperProgram_loaded b))
    (linkedRunning serialA) (linkedRunning serialB) same.stack same.returnPC
  exact ⟨_, serialA.append tailA, serialB.append tailB, by rw [List.length_append]; omega⟩

structure ABI (s out : Arm64.State) : Prop where
  stack : out.sp = s.sp
  returnPC : out.pc = s.readReg64 .lr
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  status : out.readReg64 .x0 = 0#64
  live : out.status = .Running

structure Output {base : Word} (call : Invocation base) (out : Arm64.State) : Prop where
  digest : ∀ i : Fin 64, out.mem.read8 (call.view.readReg64 .x1 + BitVec.ofNat 64 i.val) =
    (sha512 call.message).2[i.val].toBitVec
  abi : ABI call.view out
  shared : ∀ p, call.memory.scope.shared p → out.mem.cells p = call.view.mem.cells p

private theorem callerStatus {base : Word} (call : Invocation base) :
    call.returned.readReg64 .x0 = 0#64 := by
  let ready := zeroStatus call.finalized
  let released := releaseLocals ready 208#12
  have frame := SeedFrameReturn.zeroStatus (callerWrapperFrame call)
  have address : ready.sp + 208#64 = call.view.sp - 96#64 := by
    rw [show ready.sp = _ from frame.stack, SeedRoutine.locals, BitVec.sub_add_cancel]
  have aligned : (ready.sp + 208#64) &&& 15#64 = 0#64 := by rw [address]; exact frame.aligned
  have read : ∀ i : Fin 12, ready.mem.canRead (ready.sp + 208#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [address]
    exact frame.read i
  have finish := leave_caller ready 208#12 (beq_iff_eq.mpr aligned) read
  change (runDecoded SeedRoutine.wrapper.restore ready).readReg64 .x0 = _
  rw [show runDecoded SeedRoutine.wrapper.restore ready = restoreState released 96#64 from finish]
  have zero : ready.readReg64 .x0 = 0#64 := rfl
  simpa (config := {decide := true}) [restoreState, restoreRegs, released, releaseLocals,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write] using zero

theorem callerABI {base : Word} (call : Invocation base) : ABI call.view call.returned :=
  let a := callerWrapperReturn call
  ⟨a.stack, a.returns, a.registers, callerStatus call, a.status.trans call.caller.running⟩

private theorem digest_returned {base : Word} (call : Invocation base) (i : Fin 64) :
    call.returned.mem.read8 (call.view.readReg64 .x1 + BitVec.ofNat 64 i.val) =
      (sha512 call.message).2[i.val].toBitVec := by
  rw [show call.returned.mem = _ from (callerWrapperReturn call).memory, (callerFinalReturn call).memory]
  exact callerDigest_bytes call i

private theorem scheduledABI {s t u : Arm64.State} (before : ABI s t) (cpu : CPUProjection t = CPUProjection u) : ABI s u := by
  have regs (r : Arm64.Reg) : t.readReg64 r = u.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun v => v.readReg64 r) cpu
  exact ⟨(congrArg Arm64.State.sp cpu).symm.trans before.stack,
    (congrArg Arm64.State.pc cpu).symm.trans before.returnPC,
    fun i => (regs _).symm.trans (before.saved i),
    (regs _).symm.trans before.status, (congrArg Arm64.State.status cpu).symm.trans before.live⟩

private theorem noSharedWrite {base : Word} (call : Invocation base) (p : Word)
    (shared : call.memory.scope.shared p) : ¬call.memory.scope.exclusive p := by
  intro writes
  rcases shared with input | image <;> rcases writes with output | frame
  · exact call.caller.memory.digestInput p ⟨output, input⟩
  · exact call.caller.memory.frameInput p ⟨frame, input⟩
  · exact call.caller.memory.digestImage p ⟨output, image⟩
  · exact call.caller.memory.frameImage p ⟨frame, image⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.env
  Profile := fun _ => Unit
  scope := fun call => call.memory.scope
  accesses event := [observedAccessEvent event]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Output
  stepBound := fun call => 16000 * (messageBlocks call.message.bytes.data).length + 35200
  scheduled := fun call env es out => LinkedSchedule env 0 call.view es out
  costed := fun call env _ events out units => LinkedSchedule env 0 call.view events out ∧ units = events.length
  samePublic := Invocation.PubliclyAgrees

private theorem liftNative {base : Word} (call : Invocation base) (env : call.env) {serial : Arm64.State}
    {events} (replay : LinkedReplay call.view events serial)
    (abi : ABI call.view serial)
    (digest : ∀ i : Fin 64, serial.mem.read8 (call.view.readReg64 .x1 + BitVec.ofNat 64 i.val) =
      (sha512 call.message).2[i.val].toBitVec) :
    ∃ out, LinkedSchedule env 0 call.view events out ∧ Output call out := by
  obtain ⟨out, run, cpu, cells, frame⟩ := replay.scheduledFrame call.scoped env
  refine ⟨out, run, ⟨?_, scheduledABI abi cpu, fun p shared => frame p (.inl shared) (noSharedWrite call p shared)⟩⟩
  intro i
  let p := call.view.readReg64 .x1 + BitVec.ofNat 64 i.val
  have inside : call.memory.digest.Contains p := caller_region_contains_offset _ call.caller.memory.digestValid _ i.isLt
  exact (read8_of_cell p (cells p (.inr (.inl inside))).symm).trans (digest i)

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base call env
  have self : call.PubliclyAgrees call := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨events, paths⟩ := caller_uniform self
  obtain ⟨out, run, value⟩ := liftNative call env paths.sameA (callerABI call) (digest_returned call)
  refine ⟨out, events, run, paths.steps, value, ?_⟩
  intro e present access member
  exact (List.mem_singleton.mp member).symm ▸ paths.sameA.borrowed_accesses call.scoped e present

set_option maxRecDepth 8192 in
private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, paths⟩ := caller_uniform same
  obtain ⟨outA, runA, _, _, _⟩ := paths.sameA.scheduledFrame a.scoped envA
  obtain ⟨outB, runB, _, _, _⟩ := paths.sameB.scheduledFrame b.scoped envB
  exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

namespace sha512

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512

end Crypto.SHA512OneShot.ARM64
