import Proofs.AES128GCMAE.RISCVPublicBody
import Proofs.AES128GCMAE.RISCVBudget

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Reference (gcmRequired gcmAE_accept)

private theorem wrapper_memory_result {base : Addr} (call : Invocation base) {s : CPU}
    (body : AcceptedBody call s) (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat)
    (p : Addr) (offStack : ¬(callStack call.cpu).Contains p) (offOutput : ¬call.written.Contains p) :
    (writeOutput call s).cells p = call.cpu.mem.cells p := by
  have offWork : ¬(workingRegion call.cpu).Contains p :=
    fun hit => offStack ((stack_slot call 0 1488 (by decide)).2 p hit)
  have offCipher : ¬(ciphertextPayload call).Contains p := fun hit =>
    offOutput (written_contains call room 24 call.plaintext.bytes.size (by decide) (by omega) p hit)
  exact (write_output_frame call s room p offOutput).trans
    ((body.frame p offWork offCipher).trans (writeWords_outside _ _ _ _ p (outside_saved call p offStack)))

set_option maxRecDepth 11000 in
theorem accept_correct {base : Addr} (call : Invocation base) (env : Environment call)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ (events : List (List Access)) (out : CPU) (final : Machine),
      SailPath env.schedule 0 call.machine call.cpu events final out ∧ Result call out final ∧
      events.length ≤ budget call ∧
      (∀ group ∈ events, ∀ access ∈ group, CallAccess call.scope (memoryEvent access)) ∧
      AcceptedTrace call events := by
  obtain ⟨prior, s, entered, body, trace⟩ := accepted_body call room
  obtain ⟨events, native, returned, wrote, shape⟩ := accepted_return call entered body room
  obtain ⟨final, out, actual, agreement, view, system⟩ :=
    native.sail env 0 (BorrowAgreement.refl _ _) call.board call.view
  let ordinary := wrapperReturn (outputReady s)
  have reg (r : Reg) : out.reg r = ordinary.reg r := by unfold CPU.reg; rw [agreement.registers]
  have memory : ordinary.mem = writeOutput call s := returned.memory.trans wrote.memory
  have ref := gcmAE_accept call.key call.iv call.plaintext call.associated (wrapperOutputCapacity call.cpu).toNat room
  have success : call.reference = (0, some (sealedValue call)) := ref.1
  have layout : (sealedValue call).WellFormed := ref.2
  refine ⟨events, out, final, actual, ⟨agreement.pc.symm.trans returned.link, (reg 2#5).trans returned.stack,
    fun i => (reg _).trans (returned.registers i), fun r h => (reg r).trans (native.keeps_platform r h), view, system,
    ?_, ?_, ?_⟩, ?_, native.borrowed_accesses, ⟨s, prior, trace, body, wrote, shape⟩⟩
  · rw [success, reg, returned.status, wrote.status]
  · intro value valueEq
    rw [success] at valueEq
    cases Option.some.inj valueEq
    have fits : (sealedValue call).size ≤ call.outputExtent := call.capacity
    have encoded := sealed_encoding call body.state (accepted_capacity call body room) room
    rw [← memory] at encoded
    refine ⟨layout, fits, encoded.preserved layout fits call.outputAccess.valid ?_⟩
    intro p inside
    exact (agreement.memory p (.inr (.inr inside))).symm
  · intro p owned offStack offWritten
    exact (agreement.memory p owned).symm.trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) memory).trans
        (wrapper_memory_result call body room p offStack offWritten))
  · rw [shape, List.length_append, List.length_append, writeback_events_length, return_events_length]
    have bound := trace.bounded
    exact le_trans (by omega) (Nat.le_max_right _ _)

end Crypto.AES128GCMAE.RISCV64
