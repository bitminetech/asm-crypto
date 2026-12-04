import Proofs.BlsFp6Add.RISCVOuter

namespace Crypto.BlsFp6Add.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFp2Add.RISCV64 (reservedMemory)
local notation "Fp2Boundary" => Crypto.BlsFp2Add.RISCV64.Boundary
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index aligned_link)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.RISCV64 (callerLeave savedBase frameSlotAddress savedOffset
  caller_return_memory caller_return_pc caller_return_stack caller_return_slot)
open Crypto.AES128CTR.RISCV64 (run_core)

local notation "F2" => Crypto.BlsFp2Add.RISCV64.execute
local notation "F2dst" => Crypto.BlsFp2Add.RISCV64.destination
local notation "F2left" => Crypto.BlsFp2Add.RISCV64.left
local notation "F2right" => Crypto.BlsFp2Add.RISCV64.right
local notation "F2stack" => Crypto.BlsFp2Add.RISCV64.stack
local notation "F2table" => Crypto.BlsFp2Add.RISCV64.constants

set_option maxRecDepth 8192 in
theorem child_addresses (s curr : CPU) (lane : Fin 3) (ready : Ready s curr lane) :
    F2dst (dispatch lane curr) = coefficientRegion (destination s).base lane ∧
      F2left (dispatch lane curr) = coefficientRegion (left s).base lane ∧
      F2right (dispatch lane curr) = coefficientRegion (right s).base lane ∧
      F2stack (dispatch lane curr) = nestedArea s ∧ F2table (dispatch lane curr) = constants s := by
  have pc := dispatch_target s lane curr ready.pc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg (fun base => Crypto.Baseline.Region.mk base 96)
      ((dispatch_reg lane curr 10#5 (by decide)).trans ready.output)
  · exact congrArg (fun base => Crypto.Baseline.Region.mk base 96)
      ((dispatch_reg lane curr 11#5 (by decide)).trans ready.left)
  · exact congrArg (fun base => Crypto.Baseline.Region.mk base 96)
      ((dispatch_reg lane curr 12#5 (by decide)).trans ready.right)
  · change Crypto.Baseline.Region.mk ((dispatch lane curr).reg 2#5 - 112#64) 112 = _
    rw [dispatch_reg lane curr 2#5 (by decide), ready.stack]
    simp [nestedArea, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    try rfl
  · exact congrArg (fun base =>
      Crypto.Baseline.Region.mk (Crypto.BlsFpAdd.RISCV64.constantAddr
        (base + BitVec.ofInt 64 Crypto.BlsFp2Add.riscvReferenceDelta)) 48) pc

end Crypto.BlsFp6Add.RISCV64
