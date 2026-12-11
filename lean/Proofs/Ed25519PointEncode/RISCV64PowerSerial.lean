import Proofs.Ed25519PointEncode.RISCV64PowerCaller

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.Ed25519.FePow.RISCV64 (scope completeEvents SerialResult completeState fieldAt field_view serial_run
  complete_count restore_trace scope_view)
open Crypto.BlsFpSqrt.ARM64.Restricted (view)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_register view_pc)

theorem serialPower {base : Addr} (c : Invocation base) :
    let call := powerCaller c
    ∃ out events, BorrowedSailTrace (scope (powerBase base) call.cpu).protected call.cpu events out ∧
      events.length ≤ Crypto.Ed25519.FePow.RISCV64.instructionBound ∧
      out.reg 2#5 = call.cpu.reg 2#5 ∧
      out.pc = call.cpu.reg 1#5 ∧ out.reg 10#5 = 0#64 ∧
      (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
        call.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧
      (∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = call.cpu.reg r) ∧
      fieldAt out (call.cpu.reg 12#5) = Crypto.Ed25519.FePow.foldedReference
        (fieldAt call.cpu (call.cpu.reg 10#5)) (fieldAt call.cpu (call.cpu.reg 11#5)) ∧
      (∀ p, ¬(scope (powerBase base) call.cpu).exclusive p → out.mem.cells p = call.cpu.mem.cells p) ∧
      events = completeEvents call.clipped 255 ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope (powerBase base) call.cpu) (memoryEvent a) := by
  let call := powerCaller c
  let area := scope (powerBase base) call.cpu
  have initial : call.clipped.cpu = view area call.cpu := rfl
  have geometry : (scope (powerBase base) call.clipped.cpu) = area := rfl
  obtain ⟨trace, result⟩ := serial_run call.clipped 255 rfl
  have owned := trace.accesses call.clipped.permissions
  obtain ⟨serial, full, same, frame⟩ := restore_trace (scope := area)
    (congrArg BorrowScope.protected geometry ▸ trace) call.cpu initial
  refine ⟨serial, _, full, complete_count call.clipped 255 (by decide), ?_, ?_, ?_, ?_, ?_, ?_, frame, rfl, ?_⟩
  · simpa only [same, initial, view_register] using result.stack
  · simpa only [same, initial, view_pc, view_register] using result.returns
  · simpa only [same, view_register] using result.status
  · intro i
    simpa only [same, initial, view_register] using result.saved i
  · intro r h
    simpa only [same, initial, view_register] using result.platform r h
  · simpa only [same, initial, view_register, field_view] using result.exactBytes
  · exact geometry ▸ owned

end Crypto.Ed25519.PointEncode.RISCV64
