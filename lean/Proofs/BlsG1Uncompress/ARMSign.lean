import Proofs.BlsG1Uncompress.ARMSignAdmission
import Proofs.BlsFpSignBit.ARMStandardResult
import Proofs.BlsFpSignBit.ARMStandardTrace

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (restore_linked_path view view_reg view_mem)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsG2Compress.ARM64 (field_words_view)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)

local notation "SignInvocation" => Crypto.BlsFpSignBit.ARM64.StandardCall.Invocation
local notation "signScope" => Crypto.BlsFpSignBit.ARM64.StandardCall.scope
local notation "signInput" => Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion
local notation "signOutput" => Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion
local notation "signStack" => Crypto.BlsFpSignBit.ARM64.StandardCall.stackRegion
local notation "signReference" => Crypto.BlsFpSignBit.reference

private theorem serial_sign {base : Address} (p : SignInvocation base) :
    ∃ out events, LinkedExecution (Crypto.BlsFpSignBit.ARM64.StandardCall.imageAt base) p.cpu events out ∧
      Crypto.BlsFpSignBit.ARM64.StandardCall.Result p out := by
  open Crypto.BlsFpSignBit.ARM64.StandardCall in
  obtain ⟨_, _, _, nested, result, _, mem⟩ := p.child_path
  have memory := p.nested_memory mem
  have encoded := Invocation.sign_result result memory
  have returned := Invocation.return_facts result memory encoded
  obtain ⟨_, _, _, path⟩ := p.native_path nested result encoded returned
  exact ⟨_, _, path.linked, serial_result result encoded returned memory⟩

structure PhysicalSign (base : Address) (entry out : State) : Prop where
  value : out.mem.read64 (signOutput entry).base =
    signReference (readWords entry.mem (signInput entry).base).bytes
  status : out.readReg64 .x0 = 0
  returns : out.pc = entry.readReg64 .lr
  live : out.status = .Running
  stack : out.sp = entry.sp
  saved : ∀ r : Fin 31, 18 ≤ r.val →
    out.readReg64 (.gpr (BitVec.ofNat 5 r.val)) = entry.readReg64 (.gpr (BitVec.ofNat 5 r.val))
  frame : ∀ p, ¬(signScope (signAt base) entry).exclusive p → out.mem.cells p = entry.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3700000 in
theorem sign_lift {base : Address} (entry : State) (p : SignInvocation (signAt base))
    (cpu : p.cpu = signView base entry) {serialEnd : State} {events : List InstructionObservation}
    (serial : LinkedExecution (Crypto.BlsFpSignBit.ARM64.StandardCall.imageAt (signAt base)) p.cpu events serialEnd)
    (result : Crypto.BlsFpSignBit.ARM64.StandardCall.Result p serialEnd) :
    ∃ out, LinkedExecution (Crypto.BlsFpSignBit.ARM64.StandardCall.imageAt (signAt base)) entry events out ∧
      PhysicalSign base entry out := by
  obtain ⟨out, actual, isView, stays⟩ := restore_linked_path serial entry cpu
  have keep (r : Arm64.Reg) : p.cpu.readReg64 r = entry.readReg64 r := by rw [cpu, signView, view_reg]
  have afterReg (r : Arm64.Reg) : serialEnd.readReg64 r = out.readReg64 r := by rw [isView, view_reg]
  have stackIn : p.cpu.sp = (signView base entry).sp := congrArg State.sp cpu
  refine ⟨out, actual, ⟨?_, ?_, ?_, ?_, ?_, ?_, stays⟩⟩
  · have word := result.value
    rw [isView, cpu] at word
    change (view _ out).mem.read64 (signOutput entry).base =
      signReference (readWords (signView base entry).mem (signInput entry).base).bytes at word
    simpa only [signView, view_mem, restricted_read64, field_words_view] using word
  · exact (afterReg _).symm.trans result.statusCode
  · exact (congrArg State.pc isView).symm.trans (result.returns.trans (keep _))
  · exact (congrArg State.status isView).symm.trans result.running
  · exact (congrArg State.sp isView).symm.trans (result.abi.stack.trans stackIn)
  · intro i held
    exact (afterReg _).symm.trans ((result.abi.x18_to_x30 i held).trans (keep _))


theorem sign_physical {base : Address} (entry : State) (p : SignInvocation (signAt base))
    (cpu : p.cpu = signView base entry) :
    ∃ out events, LinkedExecution (Crypto.BlsFpSignBit.ARM64.StandardCall.imageAt (signAt base)) entry events out ∧
      PhysicalSign base entry out := by
  obtain ⟨serialEnd, events, serial, result⟩ := serial_sign p
  obtain ⟨out, actual, facts⟩ := sign_lift entry p cpu serial result
  exact ⟨out, events, actual, facts⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem paired_sign_serial {base : Address} {a b : SignInvocation base}
    (same : Crypto.BlsFpSignBit.ARM64.StandardCall.SamePublic a b) :
    ∃ outA outB events, events.length ≤ 520 ∧
      LinkedExecution (Crypto.BlsFpSignBit.ARM64.StandardCall.imageAt base) a.cpu events outA ∧
      LinkedExecution (Crypto.BlsFpSignBit.ARM64.StandardCall.imageAt base) b.cpu events outB ∧
      Crypto.BlsFpSignBit.ARM64.StandardCall.Result a outA ∧ Crypto.BlsFpSignBit.ARM64.StandardCall.Result b outB := by
  open Crypto.BlsFpSignBit.ARM64.StandardCall in
  obtain ⟨_, _, _, nestedA, resultA, _, memA⟩ := a.child_path
  obtain ⟨_, _, _, nestedB, resultB, _, memB⟩ := b.child_path
  have memoryA := a.nested_memory memA
  have memoryB := b.nested_memory memB
  have encodedA := Invocation.sign_result resultA memoryA
  have encodedB := Invocation.sign_result resultB memoryB
  have returnedA := Invocation.return_facts resultA memoryA encodedA
  have returnedB := Invocation.return_facts resultB memoryB encodedB
  obtain ⟨_, _, _, pathA⟩ := a.native_path nestedA resultA encodedA returnedA
  obtain ⟨_, _, _, pathB⟩ := b.native_path nestedB resultB encodedB returnedB
  have sameTrace := public_trace same pathA pathB resultA resultB memoryA memoryB
    encodedA encodedB returnedA returnedB
  refine ⟨_, _, _, ?_, pathA.linked, sameTrace.symm ▸ pathB.linked,
    serial_result resultA encodedA returnedA memoryA, serial_result resultB encodedB returnedB memoryB⟩
  simp only [List.length_append, List.length_singleton, pathA.entryProof.event_count,
    pathA.child.entry.event_count, pathA.child.multiply.event_count, pathA.child.tail.event_count,
    pathA.encoding.event_count, pathA.tail.event_count]
  rw [Crypto.BlsFpMul.ARM64.StandardCall.stepCount]
  decide +kernel

theorem paired_sign_physical {base : Address} (left right : State)
    (p q : SignInvocation (signAt base)) (viewP : p.cpu = signView base left)
    (viewQ : q.cpu = signView base right) (same : Crypto.BlsFpSignBit.ARM64.StandardCall.SamePublic p q) :
    ∃ outP outQ events, events.length ≤ 520 ∧
      LinkedExecution (Crypto.BlsFpSignBit.ARM64.StandardCall.imageAt (signAt base)) left events outP ∧
      LinkedExecution (Crypto.BlsFpSignBit.ARM64.StandardCall.imageAt (signAt base)) right events outQ ∧
      PhysicalSign base left outP ∧ PhysicalSign base right outQ := by
  obtain ⟨_, _, events, bound, pathP, pathQ, resultP, resultQ⟩ := paired_sign_serial same
  obtain ⟨outP, actualP, factsP⟩ := sign_lift left p viewP pathP resultP
  obtain ⟨outQ, actualQ, factsQ⟩ := sign_lift right q viewQ pathQ resultQ
  exact ⟨outP, outQ, events, bound, actualP, actualQ, factsP, factsQ⟩

structure SignOutcome (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out (CallSite.sign.offset + 4)
  value : out.mem.read64 (signArea origin).base = signReference (readWords before.mem (yArea origin).base).bytes
  frame : ∀ p, ¬(signFrame origin).Contains p → ¬(signArea origin).Contains p →
    out.mem.cells p = before.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3500000 in
theorem sign_call {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s CallSite.sign.start) (ctx : Context base c.cpu s)
    (canonical : (readWords s.mem (yArea c.cpu).base).value < modulus) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ SignOutcome base c.cpu s out := by
  let e := entered .sign s
  have transfer := entered_effect .sign base s cur.pc
  have bytes := sign_geometry cur
  have call := invoke_segment .sign cur.pc (ctx.loaded .wrapper) cur.live
  have inner := ctx.advance call (fun a _ => congrArg (fun m : Arm64.Memory => m.cells a) transfer.memory)
    (fun a _ => congrArg (fun m : Arm64.Memory => m.cells a) transfer.memory)
  let proof := signInvocationAt c e bytes inner (transfer.live.trans cur.live) transfer.pc
    (transfer.stack.trans cur.stack) transfer.link (by rw [transfer.memory]; exact canonical)
  obtain ⟨out, _, trace, signed⟩ := sign_physical e proof rfl
  have returned : Cursor base c.cpu out (CallSite.sign.offset + 4) :=
    ⟨signed.returns.trans transfer.link, signed.stack.trans (transfer.stack.trans cur.stack),
      (signed.saved 19 (by decide)).trans (transfer.input.trans cur.inputPointer),
      (signed.saved 20 (by decide)).trans (transfer.output.trans cur.outputPointer),
      (signed.saved 21 (by decide)).trans (transfer.header.trans cur.header), signed.live⟩
  refine ⟨out, _, call.append (embed_sign trace), ⟨returned, ?_, ?_⟩⟩
  · have value := signed.value
    rwa [bytes.destination, bytes.source, transfer.memory] at value
  · intro a codeAway valueAway
    have outside : ¬(signScope (signAt base) e).exclusive a := by
      change ¬((signStack e).Contains a ∨ (signOutput e).Contains a)
      rw [bytes.stack, bytes.destination]
      exact fun h => h.elim codeAway valueAway
    exact (signed.frame a outside).trans (congrArg (fun m : Arm64.Memory => m.cells a) transfer.memory)

end Crypto.BlsG1Uncompress.ARM64
