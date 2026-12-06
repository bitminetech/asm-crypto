import Proofs.SHA512OneShot.RISCV64CallerWrapperSail
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace NativeOp nativeInstruction PermittedNativeTrace)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure Invocation.Env {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule call.memory.scope.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess call.memory.scope (event tick state)

structure Invocation.PubliclyAgrees {base : Addr} (a b : Invocation base) : Prop where
  flow : PublicFlow [0, 2, 10, 11] a.view b.view
  returnAddress : a.view.reg 1#5 = b.view.reg 1#5
  extent : a.extent = b.extent
  offset : a.message.offset = b.message.offset
  length : a.message.bytes.size = b.message.bytes.size

private theorem caller_source {base : Addr} (call : Invocation base) :
    seedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry call.view)) =
      call.view.reg 10#5 + BitVec.ofNat 64 call.message.offset := by
  rw [seedUpdateInput, (wrapperUpdate_encoded call (callerInit call)).offset,
    (wrapperUpdateEntry_view call.view (callerInit call)).src, seedWrapperDescriptor]

private theorem caller_uniform {base : Addr} {a b : Invocation base} (same : a.PubliclyAgrees b) :
    ∃ es, BorrowedSailTrace a.memory.scope.protected a.view es (runSHA512 a.view a.message) ∧
      BorrowedSailTrace b.memory.scope.protected b.view es (runSHA512 b.view b.message) ∧
      es.length ≤ 16400 * (messageBlocks a.message.bytes.data).length + (a.message.bytes.size % 128) * 32 + 42100 := by
  apply runSHA512_sailTracePublic a.message b.message same.length (callerWrapperPlacement a)
    (callerWrapperPlacement b) (wrapperFromCaller a) (wrapperFromCaller b) a.scoped b.scoped same.flow
  rw [caller_source, caller_source, same.offset, same.flow.regs 10#5 (by decide)]

private theorem allowed {P : Addr → Prop} {s out events} (path : BorrowedSailTrace P s events out) :
    PermittedNativeTrace s events out := by
  induction path with
  | nil => exact .nil _
  | step one rest ih => exact .step _ one.permitted.permitted ih

structure ScheduledResult {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  functional : WrapperResult call.view out call.message
  shared : ∀ p, call.memory.scope.shared p → out.mem.cells p = call.view.mem.cells p

private def scheduled {base : Addr} (call : Invocation base) (env : call.Env)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
    call.machine call.view events next out ∧ StateAgrees next out ∧ SystemRegistersAgree call.machine next

private theorem liftNative {base : Addr} (call : Invocation base) (env : call.Env)
    {serial : CPU} {events}
    (path : BorrowedSailTrace call.memory.scope.protected call.view events serial)
    (reference : WrapperResult call.view serial call.message) :
    ∃ out, scheduled call env events out ∧ ScheduledResult call out := by
  obtain ⟨next, out, run, state, same, system⟩ :=
    path.schedule env.schedule 0 call.view (BorrowAgreement.refl _ _) call.machine call.board call.agreement
  have equalRegisters (r : Crypto.RISCV64.Reg) : out.reg r = serial.reg r := by
    unfold CPU.reg
    rw [same.registers]
  refine ⟨out, ⟨next, run, state, system⟩, ⟨⟨⟨(equalRegisters _).trans reference.abi.stack,
    same.pc.symm.trans reference.abi.returns, (equalRegisters _).trans reference.abi.status,
    fun i => (equalRegisters _).trans (reference.abi.saved i)⟩, ?_⟩, ?_⟩⟩
  · intro i
    have within : call.memory.digest.Contains (call.view.reg 11#5 + BitVec.ofNat 64 i.val) :=
      caller_region_contains_offset _ call.caller.memory.digestValid _ i.isLt
    have byte := (same.memory _ (.inr (.inl within))).symm
    unfold Arm64.Memory.read8
    rw [byte]
    exact reference.digest i
  · intro p held
    have unwritable : ((call.view.mem.perm p).w && !(call.view.mem.perm p).x) = false := by
      cases h : ((call.view.mem.perm p).w && !(call.view.mem.perm p).x)
      · rfl
      · have writable := call.scoped.write p h
        rcases held with input | image <;> rcases writable with digest | frame
        · exact (call.caller.memory.digestInput p ⟨digest, input⟩).elim
        · exact (call.caller.memory.frameInput p ⟨frame, input⟩).elim
        · exact (call.caller.memory.digestImage p ⟨digest, image⟩).elim
        · exact (call.caller.memory.frameImage p ⟨frame, image⟩).elim
    exact (same.memory p (.inl held)).symm.trans ((allowed path).readOnly p unwritable)

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Env
  Profile := fun _ => Unit
  scope := fun call => call.memory.scope
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := ScheduledResult
  stepBound := fun call =>
    16400 * (messageBlocks call.message.bytes.data).length + (call.message.bytes.size % 128) * 32 + 42100
  scheduled := scheduled
  costed := fun call env _ events out cost => scheduled call env events out ∧ cost = events.length
  samePublic := Invocation.PubliclyAgrees

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base call env
  have reflexive : call.PubliclyAgrees call := ⟨⟨rfl, fun _ _ => rfl⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨events, trace, _, count⟩ := caller_uniform reflexive
  obtain ⟨out, run, result⟩ := liftNative call env trace (caller_reference call)
  refine ⟨out, events, run, count, result, ?_⟩
  intro e found access member
  have mapped : access ∈ e.map memoryEvent := member
  obtain ⟨native, inStep, rfl⟩ := List.mem_map.mp mapped
  exact trace.accesses call.scoped e found native inStep

set_option maxRecDepth 8192 in
private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, left, right, _⟩ := caller_uniform same
  obtain ⟨outA, runA, _⟩ := liftNative a envA left (caller_reference a)
  obtain ⟨outB, runB, _⟩ := liftNative b envB right (caller_reference b)
  exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

namespace sha512

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512

end Crypto.SHA512OneShot.RISCV64
