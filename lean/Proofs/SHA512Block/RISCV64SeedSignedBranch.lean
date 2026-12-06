import Proofs.SHA512Block.RISCV64SeedSailProjection
import Proofs.RISCV64.SailExtensions

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.RISCV64.SailPort
open LeanRV64D (instruction)

/-- The signed loop branch is the only SHA seed compressor caller operation
outside the shared Poly1305 scalar instruction vocabulary. -/
theorem signedBranch_sail (s : CPU) (r : Reg) (offset : BitVec 13)
    (even : Sail.BitVec.access (s.pc + offset.signExtend 64) 0 = 0#1)
    (fetch : FetchPlacement s.mem s.pc) {machine : Machine}
    (board : ScalarBoard machine) (view : StateAgrees machine s)
    (decoded : let resumed := resumeRAM machine s.mem
      decodeFetched resumed (instructionBits s.mem s.pc) =
        some (4, .ok (.BTYPE (offset, .Regidx 0, .Regidx r, .BGE)) resumed)) :
    let op := Crypto.AES128CTR.RISCV64.Op.branchNonnegative r (offset.signExtend 64)
    let next := op.step s
    ∃ out, SeedRun 0 machine s [[.fetch s.pc 4]] out next ∧
      StateAgrees out next ∧ SystemRegistersAgree machine out := by
  let resumed := resumeRAM machine s.mem
  have rb : ScalarBoard resumed := board.replaceRAM _
  have ready : StateAgrees resumed s := resumeRAM_registers machine s _ view.regs
  obtain ⟨out,retired,agrees,preserved⟩ := aes_bgez_retires resumed s ready r offset _ rb.misa (by decide) even
  have moved := stepScalar_of_fetch (rb.fetch ready.regs.pc ready.ram fetch) decoded rb.compressed retired
  have stable : SystemRegistersAgree machine resumed := fun _ _ => rfl
  let op := Crypto.AES128CTR.RISCV64.Op.branchNonnegative r (offset.signExtend 64)
  have projects : aesInstruction (4, .BTYPE (offset, .Regidx 0, .Regidx r, .BGE)) = some op := rfl
  have same : s.write (unchangedMemory.advance 0 s) = s := by cases s; rfl
  have reads : unchangedMemory.advance 0 s = s.mem := rfl
  have run : SeedRun 0 machine s [[.fetch s.pc 4]] out (op.step s) := by
    apply OpSchedule.cons (op := op) (ast := .BTYPE (offset, .Regidx 0, .Regidx r, .BGE))
    · change decodeFetched (resumeRAM machine (s.write (unchangedMemory.advance 0 s)).mem)
        (instructionBits (s.write (unchangedMemory.advance 0 s)).mem (s.write (unchangedMemory.advance 0 s)).pc) = _
      rw [same]
      exact decoded
    · exact projects
    · rw [reads]
      exact moved
    · rw [same]
      exact .nil _ _ _
  exact ⟨out, run, agrees, stable.trans preserved⟩

end Crypto.SHA512Block.RISCV64
