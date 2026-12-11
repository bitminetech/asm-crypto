import Proofs.BlsFp6NegStandard.RISCVCall

namespace Crypto.BlsFp6NegStandard.RISCV64

open Crypto.BlsFp6Neg

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFp2Add.RISCV64 (reservedMemory)
local notation "Fp2Boundary" => Crypto.BlsFp2NegStandard.RISCV64.Boundary
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index aligned_link)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.RISCV64 (callerLeave savedBase frameSlotAddress savedOffset
  caller_return_memory caller_return_pc caller_return_stack caller_return_slot)
open Crypto.AES128CTR.RISCV64 (run_core)

local notation "F2" => Crypto.BlsFp2NegStandard.RISCV64.execute
local notation "F2dst" => Crypto.BlsFp2NegStandard.RISCV64.destination
local notation "F2left" => Crypto.BlsFp2NegStandard.RISCV64.left
local notation "F2stack" => Crypto.BlsFp2NegStandard.RISCV64.stack
local notation "F2table" => Crypto.BlsFp2NegStandard.RISCV64.constants

private theorem read_layout (m : Crypto.RISCV64.Memory) (p : Word) :
    Crypto.BlsFp2NegStandard.RISCV64.readCoefficients m p = readFp2 m p := rfl

attribute [local irreducible] Crypto.BlsFp2NegStandard.RISCV64.execute dispatch readFp2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem advance (s curr : CPU) (b : Boundary s) (lane : Fin 3)
    (ready : Ready s curr lane) (progress : MemoryProgress s curr lane.val) :
    Returned s (F2 (dispatch lane curr)) lane ∧ MemoryProgress s (F2 (dispatch lane curr)) (lane.val + 1) := by
  let call := dispatch lane curr
  have callMemory : call.mem = curr.mem := dispatch_mem lane curr
  have entry := entry_facts s curr b lane ready progress
  have effect := coefficient_effect call entry.boundary
  refine ⟨call_result s curr lane ready entry.boundary, ?_, ?_⟩
  · intro p noStack noOutput
    have notFrame : ¬(F2stack call).Contains p := by rw [entry.frame]; exact noStack
    have noLane : ¬(F2dst call).Contains p := by rw [entry.output]; exact noOutput lane (by omega)
    exact (effect.frame p noLane notFrame).trans
      ((congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) callMemory).trans
        (progress.frame p noStack (fun i earlier => noOutput i (by omega))))
  · intro i included
    by_cases same : i = lane
    · subst i
      have words := effect.value
      rw [entry.output, entry.expected, read_layout] at words
      exact words
    · have earlier : i.val < lane.val := by
        have different : i.val ≠ lane.val := fun eq => same (Fin.ext eq)
        omega
      have keep : readFp2 (F2 call).mem (coefficientRegion (destination s).base i).base =
          readFp2 curr.mem (coefficientRegion (destination s).base i).base := by
        apply fp2_bytes_agree _ _ (fp2_boundary b.dstValid i)
        intro p inside
        rw [← callMemory]
        apply effect.frame
        · rw [entry.output]
          intro overwritten
          exact coefficients_disjoint b.dstValid b.dstValid (.inl rfl) lane i (Ne.symm same) p ⟨overwritten, inside⟩
        · rw [entry.frame]
          intro scratchByte
          exact b.separateOutput p ⟨nested_in_stack s p scratchByte, coefficient_in_full b.dstValid i inside⟩
      exact keep.trans (progress.words i earlier)

end Crypto.BlsFp6NegStandard.RISCV64
