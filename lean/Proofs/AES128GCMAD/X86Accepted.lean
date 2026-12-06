import Proofs.AES128GCMAD.X86Plaintext

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory returnCode staticEvents)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (observations encrypt4_pushes_outside)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapperStack wrapperReturn wrapperOutputCapacity callStack outputBuffer)
open Crypto.Reference (gcmAD_accept)

private theorem preserved_capacity {base : Val} (call : Invocation base) {s : Cpu}
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat)
    (frame : ∀ p, ¬(workingRegion call.cpu).Contains p → ¬(successWritten call).Contains p →
      s.mem.read p = (pushedMemory call.cpu 6).read p) :
    s.mem.readSize .q (call.cpu.regs.get .r8) = wrapperOutputCapacity call.cpu := by
  have extent := room.trans call.capacity
  unfold wrapperOutputCapacity
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  let p := call.cpu.regs.get .r8 + BitVec.ofNat 64 i
  have raw := caller_region_contains_offset _ call.outputAccess.valid i (by change i < call.outputExtent; have := call.headers; omega)
  have away : ¬(callStack call.cpu).Contains p := fun hit => call.stackOutput p ⟨hit, raw⟩
  have header : (regionSlice (outputBuffer call.cpu call.outputExtent) 0 8).Contains p := by
    have loc := caller_region_contains_offset _ (regionSlice_valid _ 0 8 call.outputAccess.valid call.headers) i hi
    simpa only [p, regionSlice, outputBuffer, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using loc
  have outside : ¬(successWritten call).Contains p := fun hit =>
    regionSlices_disjoint _ 0 8 8 (16 + (call.sealed.bytes.size - 16)) call.outputAccess.valid (by decide)
      (by change 8 + (16 + (call.sealed.bytes.size - 16)) ≤ call.outputExtent; omega) p ⟨header, hit⟩
  exact (frame p (outside_stack_work call p away) outside).trans
    (encrypt4_pushes_outside _ _ (outside_saved call p away))

structure AcceptedTailTrace {base : Val} (call : Invocation base) (events : List Event) : Prop where
  sections : ∃ (deciphered : List Event) (ready : Cpu), DecipherTrace call deciphered ∧
    ready.rip = wrapperPC base exitOffset ∧ ready.ms = none ∧ ready.regs.get .rsp = wrapperStack call.cpu ∧
    events = (deciphered ++ staticEvents (wrapperPC base 0x20a) outputWrites
      (outputWriteAccesses (call.cpu.regs.get .r8))) ++ observations (returnCode 824#64 7) ready

set_option maxRecDepth 11500 in
set_option maxHeartbeats 3500000 in
theorem accepted_tail {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (tag : AfterTag call s)
    (hasTag : 16 ≤ call.sealed.bytes.size) (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat)
    (good : matched call) :
    ∃ out events, LinkedReplay (family base) call.authority s events out ∧ Result call out ∧
      events.length ≤ 18 + ctrBudget (call.sealed.bytes.size - 16) ∧ AcceptedTailTrace call events := by
  obtain ⟨decrypted, _, _, tr, bytes, frame, cost, shape⟩ := native_plaintext call start tag good room
  let ready := execute outputWrites decrypted
  let returned := wrapperReturn ready
  have extent := room.trans call.capacity
  have headerFits : 24 ≤ call.outputExtent := by omega
  obtain ⟨write, header⟩ := write_plaintext_header call (start.append tr) bytes headerFits
  have through := (start.append tr).append write
  have clean (p : Val) (offWork : ¬(workingRegion call.cpu).Contains p) (offWrite : ¬(successWritten call).Contains p) :
      ready.mem.read p = (pushedMemory call.cpu 6).read p := by
    rw [show ready.mem = _ from header.memory,
      header_leaves_payload call bytes.work headerFits p (fun h => offWrite (header_inside_written call room p h))]
    exact frame p offWork (fun h => offWrite (plaintext_inside_written call room p h))
  have saved (p : Val) (here : (regionSlice (callStack call.cpu) 1488 48).Contains p) :
      ready.mem.read p = (pushedMemory call.cpu 6).read p := by
    apply clean p
    · intro hit
      exact regionSlices_disjoint _ 0 1488 1488 48 call.stackAccess.valid (by decide)
        (by change 1488 + 48 ≤ 1536; decide) p ⟨hit, here⟩
    · intro hit
      exact call.stackOutput p ⟨(stack_slot call 1488 48 (by decide)).2 p here, written_inside_output call room p hit⟩
  obtain ⟨tail, abi⟩ := finish_wrapper call through header.pc header.live header.stack saved
  have full := (tr.append write).append tail
  have memory : returned.mem = ready.mem := abi.memory
  obtain ⟨reference, layout⟩ := gcmAD_accept call.key call.iv call.sealed call.associated _ hasTag room good
  have resultEq : call.reference = (0, some (plaintextValue call)) := reference
  have serialized := encoded_plaintext call bytes header room (preserved_capacity call room clean)
  have result : Result call returned := by
    refine ⟨abi.link, abi.stack, abi.live, abi.registers, (start.append full).keeps_platform, ?_, ?_, ?_⟩
    · rw [abi.status, header.status, resultEq]
    · intro value chosen
      rw [resultEq] at chosen
      obtain rfl := Option.some.inj chosen
      rw [memory]
      exact ⟨layout, call.capacity, serialized⟩
    · intro p _ offStack offWritten
      have off : ¬(successWritten call).Contains p := by
        simpa only [Invocation.written, resultEq, Prod.fst, if_true, successWritten] using offWritten
      rw [memory, clean p (outside_stack_work call p offStack) off]
      exact encrypt4_pushes_outside _ _ (outside_saved call p offStack)
  refine ⟨returned, _, full, result, ?_, ⟨_, ready, shape, header.pc, header.live, header.stack, rfl⟩⟩
  have outputCost : (staticEvents (wrapperPC base 0x20a) outputWrites (outputWriteAccesses (call.cpu.regs.get .r8))).length = 3 := by
    rw [Crypto.AES128GCMAE.X86_64.static_length]
    change min outputWrites.length 3 = 3
    decide +kernel
  have tailCost : (observations (returnCode 824#64 7) ready).length = 8 := by
    rw [Crypto.AES128CTR.X86_64.observations_length]
    rfl
  rw [List.length_append, List.length_append, outputCost, tailCost]
  omega

end Crypto.AES128GCMAD.X86_64
