import Proofs.SHA512Blocks.ARM64OrdinaryWrapper
import Proofs.HMACSHA256.BorrowedNative
import Proofs.Ed25519PublicKey.ARM64LinkedSchedulingCore

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (CPUProjection projection_read64 read8_of_cell caller_region_contains_offset BorrowEnvironment)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (SeedRoutine finalReturning)
open Crypto.HMACSHA256.ARM64 (savedRegister)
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

structure OrdinaryABI (s t : Arm64.State) : Prop where
  stack : t.sp = s.sp
  returnPC : t.pc = s.readReg64 .lr
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  status : t.readReg64 .x0 = 0#64
  live : t.status = .Running

structure OrdinaryResult {base : Word} (call : Invocation base) (out : Arm64.State) : Prop where
  digest : ∀ i : Fin 64, out.mem.read8 (call.view.readReg64 .x1 + BitVec.ofNat 64 i.val) =
    (Crypto.Reference.SHA512Digest.hash call.message.bytes.data)[i.val].toBitVec
  abi : OrdinaryABI call.view out
  shared : ∀ p, call.memory.scope.shared p → out.mem.cells p = call.view.mem.cells p

private theorem zeroAfterRestore (s : Arm64.State) :
    (Crypto.ARM64.Imported.runDecoded SeedRoutine.wrapper.restore (finalReturning s)).readReg64 .x0 = 0#64 := by
  have still := Crypto.AES128CTR.ARM64.decoded_register_frame (fun r => r == 0)
    SeedRoutine.wrapper.restore (finalReturning s) (by decide +kernel)
  exact (still.regs 0#5 (by decide)).trans (show (finalReturning s).readReg64 .x0 = 0#64 from rfl)

theorem ordinaryABI {base : Word} (call : Invocation base) : OrdinaryABI call.view call.out := by
  have frame := (ordinaryWrapper_replays call).abi
  exact ⟨frame.stack, frame.returns, frame.registers, zeroAfterRestore _, frame.status.trans call.caller.running⟩

private theorem scheduledABI {s t u : Arm64.State} (before : OrdinaryABI s t) (cpu : CPUProjection t = CPUProjection u) :
    OrdinaryABI s u := by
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

theorem ordinaryScheduled {base : Word} (call : Invocation base) (env : call.env) {events}
    (replay : LinkedReplay call.view events call.out) :
    ∃ out, LinkedSchedule env 0 call.view events out ∧ OrdinaryResult call out := by
  obtain ⟨out, run, cpu, cells, frame⟩ := replay.scheduledFrame call.scoped env
  refine ⟨out, run, ⟨?_, scheduledABI (ordinaryABI call) cpu, fun p shared =>
    frame p (.inl shared) (noSharedWrite call p shared)⟩⟩
  intro i
  let p := call.view.readReg64 .x1 + BitVec.ofNat 64 i.val
  have inside : call.memory.digest.Contains p := caller_region_contains_offset _ call.caller.memory.digestValid _ i.isLt
  exact (read8_of_cell p (cells p (.inr (.inl inside))).symm).trans ((ordinaryWrapper_replays call).digest i)

end Crypto.SHA512Blocks.ARM64.Caller
