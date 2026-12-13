import Proofs.BlsPsi.RISCVNegAdmission
import Proofs.BlsPsi.RISCVWrapperSail

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (Replay SailRun)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (byteLength)

theorem negate_retire {base : Addr} {c : Invocation base} {s t initial : CPU}
    {events : List (List Access)} (path : Replay BlsFpNeg.StandardImage.riscvInstructions (Child.negX.base base) s events t)
    (ctx : Context c s) (env : MemorySchedule (scope base c.cpu).protected) (tick : Nat)
    (agree : BorrowAgreement (scope base c.cpu).protected s initial)
    (ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine initial) :
    ∃ final out, SailRun env tick machine initial events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (scope base c.cpu).protected t out := by
  have held (j : Nat) (fits : j < byteLength BlsFpNeg.StandardImage.riscvInstructions+2) :
      (scope base c.cpu).protected (Child.negX.base base+BitVec.ofNat 64 j) := image_held c .negate j fits
  have borrowed := path.borrowed_accesses ctx.authority
  obtain ⟨out,scheduled,related⟩ := path.scheduled env tick agree
    (fun e he a ha => within_scope (borrowed e he a ha)) (fun j h => held j (by omega))
  let mapping := ctx.mapped.sail .negate
  have code : ScheduledCode env BlsFpNeg.StandardImage.riscvInstructions (Child.negX.base base) initial := by
    refine ⟨?_,⟨mapping.window,?_,mapping.packed⟩,fun off fits => held off (by omega),?_⟩
    · intro j fits
      have same := agree.memory _ (held j (by omega))
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ same.symm)).trans (ctx.mapped.loaded .negate j fits)
    · have same (j : Nat) (fits : j < byteLength BlsFpNeg.StandardImage.riscvInstructions+2) := agree.memory _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans mapping.executable
    · intro pos cpu exec
      have same (j : Nat) (fits : j < byteLength BlsFpNeg.StandardImage.riscvInstructions+2) := env.preserves pos cpu _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans exec
  obtain ⟨m,retired,matchesOut,stable⟩ := scheduled.to_sail Neg.sail_image code ram borrowed board state
  exact ⟨m,out,retired,matchesOut,stable,related⟩

end Crypto.BlsPsi.RISCV64
