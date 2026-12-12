import Proofs.KzgBitReversal.RISCV64Baseline
import Proofs.BorrowedState
import Proofs.RISCV64.Generated.SailKzgBitReversalDecode

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (SailTransfer)
open Crypto.ARM64.Imported (canExec_cells_eq caller_region_contains_offset read8_of_cell)
open Crypto.Poly1305.RISCV64 (Op ScheduledExecution)

private theorem decode_starts :
    checkedKzgBitReversalStarts = List.range riscvInstructions.length := by decide +kernel

private theorem validDecoded :
    (riscvInstructions.all fun bytes => (Crypto.Poly1305.RISCV64.decodeChunk bytes).any validPoly) = true := by
  decide +kernel

structure SailEnvironment {base : Addr} (call : Invocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement riscvInstructions base call.cpu.mem
  fetchSuffix : ∀ j < riscvFetchSuffix.size,
    UInt8.ofBitVec (call.cpu.mem.read8 (base + BitVec.ofNat 64 (106 + j))) = riscvFetchSuffix[j]!
  ram : ∀ p, (scope base call.array call.cpu).protected p → RAMWindow p 1

private theorem same_output {base : Addr} {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {s x y : CPU} {code : List Op} {traceA traceB : List (List Access)}
    (a : ScheduledExecution riscvInstructions base env tick s code traceA x)
    (b : ScheduledExecution riscvInstructions base env tick s code traceB y) : x = y := by
  induction a generalizing y traceB with
  | nil => cases b; rfl
  | step _ _ _ ih => cases b with | step _ _ tail => exact ih tail

def sailTransfer : SailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {base} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual ∧
      (∀ r ∈ savedRegs, readGpr actual r = readGpr env.machine r) ∧
      readGpr actual 10#5 = some 0 ∧ actual.regs.get? .PC = some (call.cpu.reg 1#5) ∧
      (∀ j < riscvFetchSuffix.size,
        UInt8.ofBitVec (out.mem.read8 (base + BitVec.ofNat 64 (106 + j))) = riscvFetchSuffix[j]!)
  realize := by
    intro base call env events out path
    have checked (m : Machine) (idx : Nat) (profile : DecodeProfile m) (fits : idx < riscvInstructions.length) :
        ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk riscvInstructions m idx := by
      apply kzgbitreversalDecodeAtStarts m profile idx
      rw [decode_starts]
      exact List.mem_range.mpr fits
    change ScheduledExecution riscvInstructions base env.legacy.schedule 0 call.cpu
      (callCode call.bits call.stride) events out at path
    obtain ⟨_, finalCPU, _, _, serial, _, result, allowed⟩ := run_call call env.legacy
    have same := same_output path serial
    rw [← same] at result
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
    refine ⟨actual, run, final, sys, ?_, ?_, ?_, ?_⟩
    · intro r keep
      rw [final.regs.gprs, env.initial.regs.gprs, result.saved r keep]
    · rw [final.regs.gprs, result.status]
    · rw [final.regs.pc, result.returns]
    · intro j fits
      let p := base + BitVec.ofNat 64 (106 + j)
      have bound : 106 + j < 108 := by change j < 2 at fits; omega
      have atCode := caller_region_contains_offset _ call.codeValid (106 + j) bound
      have kept := result.frame p (.inl (.inl atCode)) (fun h => call.arrayCode p ⟨h, atCode⟩)
      exact (congrArg UInt8.ofBitVec (read8_of_cell p kept)).trans (env.fetchSuffix j fits)

namespace kzg_bit_reversal

def requirements : BorrowedState.Requirements :=
  ⟨sailTransfer.specification, fun out => out.1.reg 10#5, fun _ => 0⟩

theorem equal : BorrowedState.Equal requirements :=
  ⟨sailTransfer.equal symbolicEqual (fun _ => units) (fun step => step.erase), fun _ _ result => result.status⟩

#print axioms equal

end kzg_bit_reversal
end Crypto.KzgBitReversal.RISCV64
