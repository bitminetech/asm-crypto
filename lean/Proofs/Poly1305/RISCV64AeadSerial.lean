import Proofs.Poly1305.RISCV64AeadSeal
import Proofs.Poly1305.RISCV64AeadOpen
import Proofs.Poly1305.RISCV64AeadContext

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access Reg MemorySchedule BorrowAgreement memoryEvent)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (frameSlot within_scope)
open Crypto.Poly1305.ARM64 (aeadResultExtent)

structure AeadInvocation.Environment {base mode} (call : AeadInvocation base mode) where
  schedule : MemorySchedule (aeadScope base mode call.cpu call.text call.aad call.capacity).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (aeadScope base mode call.cpu call.text call.aad call.capacity) (event tick s)

structure AeadResult {base mode} (call : AeadInvocation base mode) (out : CPU) : Prop where
  returns : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  globalPointer : out.reg 3#5 = call.cpu.reg 3#5
  threadPointer : out.reg 4#5 = call.cpu.reg 4#5
  status : (aeadReference call).status = some (out.reg 10#5).toNat
  output : ∀ value, (aeadReference call).output = some value →
    value.WellFormed ∧ EncodedByteList out.mem (aeadOutput call.cpu call.capacity).base value
  frame : ∀ p, (aeadScope base mode call.cpu call.text call.aad call.capacity).protected p →
    ¬(aeadStack call.cpu).Contains p →
    aeadResultExtent (aeadReference call) ≤ (p - (aeadOutput call.cpu call.capacity).base).toNat →
    out.mem.cells p = call.cpu.mem.cells p

def FinishTrace {base mode} (call : AeadInvocation base mode) (events : List (List Access)) : Prop :=
  match mode with
  | .seal => SealFinishTrace call events
  | .openPacket => OpenFinishTrace call events

structure ExitTrace {base mode} (call : AeadInvocation base mode) (events : List (List Access)) : Prop where
  path : match aeadGate mode call.text.bytes.size call.capacity with
    | some _ => events.length ≤ 30 ∧ GateTrace call events
    | none => ∃ first last, events = first ++ last ∧ AeadTagTrace call first ∧ FinishTrace call last

structure AeadTrace {base mode} (call : AeadInvocation base mode) (events : List (List Access)) : Prop where
  parts : ∃ first last, events = first ++ last ∧ ExitTrace call first ∧ last.length = 15 ∧
    TerminalTrace (callerLeave 160).dropLast (scalar .ret 2)
      (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (aeadExitOffset mode))
      [(2#5, aeadWorkspace call.cpu)] last

theorem aead_exit {base mode} (call : AeadInvocation base mode) :
    ∃ s events, AeadReplay mode base call.cpu events s ∧ AeadExitReady call s ∧ ExitTrace call events := by
  cases gate : aeadGate mode call.text.bytes.size call.capacity with
  | some code =>
    obtain ⟨s, events, replay, result, length, trace⟩ := aead_rejected_entry call gate
    exact ⟨s, events, replay, result, ⟨by rw [gate]; exact ⟨length, trace⟩⟩⟩
  | none =>
    obtain ⟨s, first, ciphertext, replay, state, tagTrace⟩ := aead_make_tag call gate
    cases mode
    · obtain ⟨out, events, path, ready, finishTrace⟩ := aead_finish_seal call replay state gate
      exact ⟨out, _, path, ready, ⟨by rw [gate]; exact ⟨first, events, rfl, tagTrace, finishTrace⟩⟩⟩
    · obtain ⟨out, events, path, ready, finishTrace⟩ := aead_finish_open call replay state gate
      exact ⟨out, _, path, ready, ⟨by rw [gate]; exact ⟨first, events, rfl, tagTrace, finishTrace⟩⟩⟩

theorem aead_serial {base mode} (call : AeadInvocation base mode) :
    ∃ out events, AeadReplay mode base call.cpu events out ∧ AeadResult call out ∧ AeadTrace call events := by
  obtain ⟨s, first, replay, exit, path⟩ := aead_exit call
  obtain ⟨out, tail, run, _, length, pc, stack, memory, status, saved, tailTrace⟩ := aead_return call replay exit.ready
  obtain ⟨gp, tp⟩ := run.context call.code call.codeGrants
  refine ⟨out, _, run, ⟨pc, stack, saved, gp, tp, ?_, ?_, ?_⟩, ⟨first, tail, rfl, path, length, tailTrace⟩⟩
  · exact exit.status.trans (congrArg (some ∘ BitVec.toNat) status.symm)
  · rw [memory]
    exact exit.output
  · intro p _ outside tail
    rw [memory]
    exact exit.frame p (caller_outside_delta _ call.stackExtent p outside) tail

theorem aead_scheduled {base mode} (call : AeadInvocation base mode) (env : call.Environment) :
    ∃ out events, AeadSchedule mode base env.schedule 0 call.cpu events out ∧ AeadResult call out ∧ AeadTrace call events ∧
      ∀ e ∈ events, ∀ a ∈ e,
        CallAccess (aeadScope base mode call.cpu call.text call.aad call.capacity) (memoryEvent a) := by
  obtain ⟨serial, events, run, result, trace⟩ := aead_serial call
  have access := run.borrowed_accesses call.permissions
  let scope := aeadScope base mode call.cpu call.text call.aad call.capacity
  have image (r : CallRoutine) (member : r ∈ aeadRoutines mode) (j : Nat)
      (hi : j < Crypto.Keccak256.byteLength (routineInstructions r)) :
      scope.protected (routineAddress base r + BitVec.ofNat 64 j) :=
    .inl (.inr ⟨r, member, caller_region_contains_offset _ (call.codeExtent r member) j hi⟩)
  have block (j : Nat) (hi : j < Crypto.ChaCha20.RISCV64.blockSize) :
      scope.protected (routineAddress base .chaCha20 + BitVec.ofNat 64 j) := by
    apply image .chaCha20 (by simp [aeadRoutines]) j
    exact hi.trans_le (by decide +kernel)
  have xor (j : Nat) (hi : j < Crypto.ChaCha20.RISCV64.xorSize) :
      scope.protected ((routineAddress base .chaCha20 + BitVec.ofNat 64 Crypto.ChaCha20.RISCV64.xorOffset) +
        BitVec.ofNat 64 j) := by
    rw [← chacha_addresses]
    apply image .chaCha20Xor (by simp [aeadRoutines]) j
    exact hi.trans_le (by decide +kernel)
  obtain ⟨out, scheduled, same⟩ := run.scheduled env.schedule image block xor 0 call.cpu (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (access e he a ha))
  have reg (r : Reg) : out.reg r = serial.reg r := by simp [CPU.reg, same.registers]
  refine ⟨out, events, scheduled, ⟨same.pc.symm.trans result.returns, (reg _).trans result.stack,
    fun i => (reg _).trans (result.saved i), (reg _).trans result.globalPointer,
    (reg _).trans result.threadPointer, result.status.trans (congrArg (some ∘ BitVec.toNat) (reg _).symm),
    ?_, ?_⟩, trace, access⟩
  · intro value good
    obtain ⟨layout, encoded⟩ := result.output value good
    have extent := mode.reference_capacity call.key call.nonce call.text call.aad call.capacity good
    exact ⟨layout, encoded.preserved layout extent.le call.outputExtent (fun p h => (same.memory p (.inr (.inr h))).symm)⟩
  · intro p owned outside unused
    exact (same.memory p owned).symm.trans (result.frame p owned outside unused)

end Crypto.Poly1305.RISCV64
