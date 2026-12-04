import Proofs.KzgBitReversal.RISCV64Baseline
import Proofs.RISCV64.Generated.SailKzgBitReversalDecode

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (SailTransfer)
open Crypto.ARM64.Imported (canExec_cells_eq)
open Crypto.Poly1305.RISCV64 (Op ScheduledExecution)

private theorem decode_starts :
    kzgBitReversalStarts = List.range riscvInstructions.length := by decide +kernel

private theorem validDecoded :
    (riscvInstructions.all fun bytes => (Crypto.Poly1305.RISCV64.decodeChunk bytes).any validPoly) = true := by
  decide +kernel

structure SailEnvironment {base : Addr} (call : Invocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement riscvInstructions base call.cpu.mem
  ram : ∀ p, (scope base call.array).protected p → RAMWindow p 1

def sailTransfer : SailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path
    have checked (m : Machine) (idx : Nat) (profile : DecodeProfile m) (fits : idx < riscvInstructions.length) :
        ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk riscvInstructions m idx := by
      apply kzgBitReversalDecode m profile idx
      rw [decode_starts]
      exact List.mem_range.mpr fits
    obtain ⟨_, _, _, _, serial, _, _, allowed⟩ := run_call call env.legacy
    have observed := ScheduledExecution.events_eq path serial
    have executable (tick : Nat) (s : CPU)
        (before : s.mem.canExec base (Crypto.Keccak256.byteLength riscvInstructions + 2) = true) :
        (env.legacy.schedule.advance tick s).canExec base (Crypto.Keccak256.byteLength riscvInstructions + 2) = true := by
      have cells (j : Nat) (fit : j < Crypto.Keccak256.byteLength riscvInstructions + 2) :=
        env.legacy.schedule.preserves tick s _ (code_held call j fit)
      exact (canExec_cells_eq _ _ _ _ cells).symm.trans before
    have facts := ScheduledExecution.placement path call.image env.placement
      (fun j fit => code_held call j (by omega)) executable (by
        intro e he a ha kind
        exact data_window_of_scope (allowed e (observed ▸ he) a ha) env.ram kind)
    obtain ⟨actual, run, final, sys⟩ := ScheduledExecution.to_sail path facts validDecoded checked env.board env.initial
    exact ⟨actual, run, final, sys⟩

namespace kzg_bit_reversal

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal symbolicEqual (fun _ => units) (fun step => step.erase)

end kzg_bit_reversal
end Crypto.KzgBitReversal.RISCV64
