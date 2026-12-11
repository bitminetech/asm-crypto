import Proofs.BlsFp6NegStandard.RISCVAdvance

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

attribute [local irreducible] Crypto.BlsFp2NegStandard.RISCV64.execute dispatch

theorem memory_progress_congr {s a b : CPU} {count : Nat} (same : a.mem = b.mem)
    (progress : MemoryProgress s a count) : MemoryProgress s b count := by
  refine ⟨?_, ?_⟩
  · intro p stack output
    rw [← same]
    exact progress.frame p stack output
  · intro i included
    rw [← same]
    exact progress.words i included

theorem body_effect (s : CPU) (b : Boundary s) :
    Returned s (thirdReturned s) 2 ∧ MemoryProgress s (thirdReturned s) 3 := by
  have lower := Crypto.BlsFp2NegStandard.RISCV64.lower_setup s
  have initial : MemoryProgress s (firstReady s) 0 :=
    ⟨fun p _ _ => congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) lower.mem, fun i impossible => by omega⟩
  obtain ⟨one, firstMem⟩ := advance s (firstReady s) b 0 (first_ready s) initial
  have mid := next_ready s (firstReturned s) 0 1 one (by decide) (by decide)
  have midProg := memory_progress_congr (prepare_nonzero 1 (by decide) (firstReturned s)).1.symm firstMem
  obtain ⟨two, secondMem⟩ := advance s (secondReady s) b 1 mid midProg
  have upper := next_ready s (secondReturned s) 1 2 two (by decide) (by decide)
  have upperProg := memory_progress_congr (prepare_nonzero 2 (by decide) (secondReturned s)).1.symm secondMem
  exact advance s (thirdReady s) b 2 upper upperProg

end Crypto.BlsFp6NegStandard.RISCV64
