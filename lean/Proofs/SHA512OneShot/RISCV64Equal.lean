import Proofs.SHA512Blocks.RISCV64OrdinaryOneShotEqual
import Proofs.SHA512OneShot.RISCV64Observed
import Proofs.SHA512OneShot.EthLibDigest

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement Reg)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace NativeOp nativeInstruction)
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (upstream upstream_agrees)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (logicalPermission scoped_memory)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

structure NativeCall (base : Addr) where
  cpu : CPU
  message : ByteList
  extent : Nat
  authority : Authority
  caller : CallerEntry base cpu message extent authority
  machine : Machine
  board : ScalarBoard machine
  agreement : StateAgrees machine cpu
  borrowWindow : ∀ p, (callMemory base cpu extent).scope.protected p → RAMWindow p 1
  imageWindow : RAMWindow base 3032
  grants : PermissionView (logicalPermission (callMemory base cpu extent) message) cpu.mem

def NativeCall.serial {base : Addr} (call : NativeCall base) : Invocation base where
  cpu := call.cpu
  message := call.message
  extent := call.extent
  authority := call.authority
  caller := call.caller
  machine := resumeRAM call.machine (logicalState (callMemory base call.cpu call.extent) call.message call.cpu).mem
  board := call.board.replaceRAM _
  agreement := resumeRAM_registers _ call.cpu _ call.agreement.regs
  borrowWindow := call.borrowWindow
  imageWindow := call.imageWindow

abbrev NativeCall.scope {base : Addr} (call : NativeCall base) := call.serial.memory.scope

structure NativeResult {base : Addr} (call : NativeCall base) (out : CPU) : Prop where
  abi : CallABIResult call.cpu out
  digest : ∀ i : Fin 64, out.mem.read8 (call.cpu.reg 11#5 + BitVec.ofNat 64 i.val) =
    (upstream call.message).2[i.val].toBitVec
  shared : ∀ p, call.scope.shared p → out.mem.cells p = call.cpu.mem.cells p

def Scheduled {base : Addr} (call : NativeCall base) (env : call.serial.Env) (events : List (List Access)) (out : CPU) : Prop :=
  ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
    call.machine call.cpu events next out ∧ StateAgrees next out ∧ SystemRegistersAgree call.machine next

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := NativeCall
  Environment := fun call => call.serial.Env
  Profile := fun _ => Unit
  scope := NativeCall.scope
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := NativeResult
  stepBound call := 16400 * (call.message.bytes.size / 128) + 44976
  scheduled := Scheduled
  costed := fun call env _ events out cost => Scheduled call env events out ∧ cost = events.length ∧ cost ≤ 16400 * (call.message.bytes.size / 128) + 44976
  samePublic := fun a b => Invocation.PubliclyAgrees a.serial b.serial

private theorem paired {base : Addr} {a b : NativeCall base} (same : a.serial.PubliclyAgrees b.serial) :
    ∃ events, BorrowedSailTrace a.scope.protected a.serial.view events (arbitraryDone a.serial.view a.message.bytes.size) ∧
      BorrowedSailTrace b.scope.protected b.serial.view events (arbitraryDone b.serial.view b.message.bytes.size) ∧
      events.length ≤ 16400 * (a.message.bytes.size / 128) + 44976 :=
  ordinaryWrapperMatched a.serial b.serial (same.flow.regs 2#5 (by decide)) (same.flow.regs 10#5 (by decide))
    (same.flow.regs 11#5 (by decide)) same.offset same.length

set_option maxRecDepth 8192 in
private theorem lift_native {base : Addr} (call : NativeCall base) (env : call.serial.Env) {events}
    (path : BorrowedSailTrace call.scope.protected call.serial.view events
      (arbitraryDone call.serial.view call.message.bytes.size)) :
    ∃ out, Scheduled call env events out ∧ NativeResult call out := by
  have reference := ordinarySerialResult call.serial
  obtain ⟨next, out, run, state, same, system, shared⟩ :=
    schedule_observed (logical_policy_stable call.serial.memory call.message)
      (fun mem => let h := scoped_memory (m := mem) call.caller.memory; ⟨h.read, h.execute, h.write⟩)
      path env.schedule 0 call.cpu (BorrowAgreement.refl _ _) call.grants call.machine call.board call.agreement
  have equalRegisters (r : Reg) : out.reg r = (arbitraryDone call.serial.view call.message.bytes.size).reg r := by
    unfold CPU.reg
    rw [same.registers]
    rfl
  refine ⟨out, ⟨next, run, state, system⟩, ⟨⟨(equalRegisters _).trans reference.abi.stack,
    same.pc.symm.trans reference.abi.returns, (equalRegisters _).trans reference.abi.status,
    fun i => (equalRegisters _).trans (reference.abi.saved i)⟩, ?_, ?_⟩⟩
  · intro i
    let p := call.cpu.reg 11#5 + BitVec.ofNat 64 i.val
    have within : call.serial.memory.digest.Contains p :=
      caller_region_contains_offset _ call.caller.memory.digestValid _ i.isLt
    rw [upstream_agrees]
    exact (read8_of_cell p (same.memory p (.inr (.inl within))).symm).trans (reference.digest i)
  · intro p held
    apply shared p held
    intro writes
    rcases held with input | image <;> rcases writes with digest | frame
    · exact call.caller.memory.digestInput p ⟨digest, input⟩
    · exact call.caller.memory.frameInput p ⟨frame, input⟩
    · exact call.caller.memory.digestImage p ⟨digest, image⟩
    · exact call.caller.memory.frameImage p ⟨frame, image⟩

private theorem complete : specification.Complete := by
  intro base call env
  have reflexive : call.serial.PubliclyAgrees call.serial := ⟨⟨rfl, fun _ _ => rfl⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨events, trace, _, count⟩ := paired reflexive
  obtain ⟨out, run, result⟩ := lift_native call env trace
  refine ⟨out, events, run, count, result, ?_⟩
  intro e found access member
  obtain ⟨native, inStep, rfl⟩ := List.mem_map.mp (show access ∈ e.map memoryEvent from member)
  exact trace.accesses call.serial.scoped e found native inStep

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, left, right, count⟩ := paired same
  obtain ⟨outA, runA, _⟩ := lift_native a envA left
  obtain ⟨outB, runB, _⟩ := lift_native b envB right
  exact ⟨outA, outB, events, events.length, ⟨runA, rfl, count⟩, ⟨runB, rfl, same.length ▸ count⟩⟩

namespace sha512

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512
end Crypto.SHA512OneShot.RISCV64
