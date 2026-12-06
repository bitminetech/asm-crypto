import Proofs.AES128GCMAE.RISCVBoundaryTiming

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Reference (gcmRequired gcmAE)

set_option maxRecDepth 11500 in
theorem Serial.keeps_platform {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Serial base s events t) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  have checked : instructions.all (fun bytes => match decodeChunk bytes with
    | none => true
    | some op => decide (op.registerTarget ≠ some r)) = true := by
    rcases platform with rfl | rfl <;> decide +kernel
  induction run with
  | nil => rfl
  | @step s out op off rest site _ _ _ _ _ ih =>
    have selected : site.bytes ∈ instructions := by
      exact (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
    have untouched := List.all_eq_true.mp checked _ selected
    rw [site.decoded] at untouched
    exact ih.trans (op.keeps_register s r (of_decide_eq_true untouched))

theorem reject_correct {base : Addr} (call : Invocation base) (env : Environment call)
    (short : (wrapperOutputCapacity call.cpu).toNat < gcmRequired call.plaintext) :
    ∃ (out : CPU) (final : Machine), SailPath env.schedule 0 call.machine call.cpu (rejectionEvents call.cpu) final out ∧
      Result call out final ∧ (rejectionEvents call.cpu).length ≤ 41 ∧
      ∀ group ∈ rejectionEvents call.cpu, ∀ a ∈ group, Crypto.Baseline.CallAccess call.scope (memoryEvent a) := by
  obtain ⟨serial, correct, bound⟩ := reject_serial call short
  obtain ⟨out, final, actual, same, view, system⟩ := reject_positive call env short
  have reg (r : Reg) : out.reg r = (executeReject call.cpu).reg r := by unfold CPU.reg; rw [same.registers]
  have rejected : call.reference = (1, none) := by
    change gcmAE call.key call.iv call.plaintext call.associated (wrapperOutputCapacity call.cpu).toNat = _
    simp only [gcmAE, if_pos short]
  refine ⟨out, final, actual, ⟨same.pc.symm.trans correct.link, (reg 2#5).trans correct.stack,
    fun i => (reg _).trans (correct.registers i), fun r h => (reg r).trans (serial.keeps_platform r h), view, system,
    ?_, ?_, ?_⟩, bound, serial.borrowed_accesses call.permissions⟩
  · rw [rejected, reg, correct.status]
  · intro value writes
    rw [rejected] at writes
    contradiction
  · intro p owned away _
    exact (same.memory p owned).symm.trans (correct.frame p (outside_saved call p away))

end Crypto.AES128GCMAE.RISCV64
