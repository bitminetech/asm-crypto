import Proofs.Poly1305.X86AeadSeal
import Proofs.Poly1305.X86AeadOpen
import Proofs.Poly1305.X86AeadContext

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.X86_64 (Environment Event ReportedAccess byteView savedReg)
open Crypto.ChaCha20.X86_64 (blockPlatform savedVector)
open Crypto.Poly1305.ARM64 (aeadResultExtent)

abbrev AeadInvocation.Environment {base mode} (call : AeadInvocation base mode) :=
  Crypto.X86_64.Environment (aeadScope base mode call.cpu call.text call.aad call.capacity)

structure AeadResult {base mode} (call : AeadInvocation base mode) (out : Cpu) : Prop where
  returns : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  live : out.ms = none
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  platform : blockPlatform out = blockPlatform call.cpu
  vectors : ∀ r, savedVector r = true → out.getXmm r = call.cpu.getXmm r
  status : (aeadReference call).status = some (out.regs.get .rax).toNat
  output : ∀ value, (aeadReference call).output = some value →
    value.WellFormed ∧ EncodedByteList (byteView out.mem) (aeadOutput call.cpu call.capacity).base value
  frame : ∀ p, (aeadScope base mode call.cpu call.text call.aad call.capacity).protected p →
    ¬(aeadStack call.cpu).Contains p →
    aeadResultExtent (aeadReference call) ≤ (p - (aeadOutput call.cpu call.capacity).base).toNat →
    out.mem.read p = call.cpu.mem.read p

def FinishTrace {base mode} (call : AeadInvocation base mode) (events : List Event) : Prop :=
  match mode with
  | .seal => SealFinishTrace call events
  | .openPacket => OpenFinishTrace call events

structure ExitTrace {base mode} (call : AeadInvocation base mode) (events : List Event) : Prop where
  path : match aeadGate mode call.text.bytes.size call.capacity with
    | some _ => events.length ≤ 22 ∧ GateTrace call events
    | none => ∃ first last, events = first ++ last ∧ AeadTagTrace call first ∧ FinishTrace call last

structure AeadTrace {base mode} (call : AeadInvocation base mode) (events : List Event) : Prop where
  parts : ∃ first last, events = first ++ last ∧ ExitTrace call first ∧ last.length = 8 ∧ ReturnTrace call last

theorem aead_exit {base mode} (call : AeadInvocation base mode) :
    ∃ s events, AeadReplay mode base call.authority call.cpu events s ∧ AeadExitReady call s ∧ ExitTrace call events := by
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
    ∃ out events, AeadReplay mode base call.authority call.cpu events out ∧ AeadResult call out ∧ AeadTrace call events := by
  obtain ⟨s, first, replay, exit, path⟩ := aead_exit call
  obtain ⟨out, tail, run, _, length, pc, stack, live, memory, status, saved, tailTrace⟩ := aead_return call replay exit.ready
  obtain ⟨platform, vectors⟩ := run.context
  refine ⟨out, _, run, ⟨pc, live, stack, saved, platform, vectors, ?_, ?_, ?_⟩, ⟨first, tail, rfl, path, length, tailTrace⟩⟩
  · exact exit.status.trans (congrArg (some ∘ BitVec.toNat) status.symm)
  · rw [memory]
    exact exit.output
  · intro p _ outside tail
    rw [memory]
    exact exit.frame p (caller_outside_delta _ call.stackExtent p outside) tail

theorem aead_scheduled {base mode} (call : AeadInvocation base mode) (env : call.Environment) :
    ∃ out events, AeadSchedule mode base call.authority env 0 call.cpu events out ∧ AeadResult call out ∧ AeadTrace call events ∧
      ∀ e ∈ events, CallAccess (aeadScope base mode call.cpu call.text call.aad call.capacity) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨serial, events, run, result, trace⟩ := aead_serial call
  let scope := aeadScope base mode call.cpu call.text call.aad call.capacity
  have image (r : CallRoutine) (member : r ∈ aeadRoutines mode) (j : Nat)
      (hi : j < Crypto.Keccak256.byteLength (routineInstructions r)) :
      scope.protected (routineAddress base r + BitVec.ofNat 64 j) :=
    .inl (.inr (.inr ⟨r, member, caller_region_contains_offset _ (call.codeExtent r member) j hi⟩))
  have block (j : Nat) (hi : j < Crypto.ChaCha20.X86_64.blockSize) :
      scope.protected (routineAddress base .chaCha20 + BitVec.ofNat 64 j) :=
    image .chaCha20 (by simp [aeadRoutines]) j (hi.trans_le (by decide +kernel))
  obtain ⟨m, scheduled, same⟩ := run.scheduled env call.scopeRights image block 0 call.cpu.mem (KeepsBorrowed.refl _ _)
  have entry : {call.cpu with mem := call.cpu.mem} = call.cpu := by cases call.cpu; rfl
  rw [entry] at scheduled
  let out := {serial with mem := m}
  refine ⟨out, events, scheduled, ⟨result.returns, result.live, result.stack, result.saved, result.platform,
    result.vectors, result.status, ?_, ?_⟩, trace, run.borrowed_accesses call.scopeRights⟩
  · intro value good
    obtain ⟨layout, encoded⟩ := result.output value good
    have extent := mode.reference_capacity call.key call.nonce call.text call.aad call.capacity good
    refine ⟨layout, encoded.preserved layout extent.le call.outputExtent ?_⟩
    intro p h
    exact congrArg (fun b => some (none, b)) (same p (.inr (.inr h)))
  · intro p owned outside unused
    exact (same p owned).trans (result.frame p owned outside unused)

end Crypto.Poly1305.X86_64
