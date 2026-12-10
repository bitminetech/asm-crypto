import Proofs.BlsFpSqrt.RISCVStandardDecisionReplay
import Proofs.BlsFpSqrt.RISCVFinishReplay
import Proofs.BlsFpSqrt.RISCVCopyReplay

namespace Crypto.BlsFpSqrt.RISCV64.Standard
open Crypto.BlsFpSqrt.RISCV64 (chosen decide_words copied copy_result)

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.BlsG1Neg (copiedMemory copyRegion copied_words_memory)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead)

structure AtTail {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base + (if accepted c.cpu then 98#64 else 154#64)
  stack : s.reg 2#5 = (candidateArea c.cpu).base
  destination : s.reg 9#5 = (outputArea c.cpu).base
  value : (readLimbs s.mem (candidateArea c.cpu).base).value = candidateValue c.cpu
  permission : ∀ p, s.mem.perm p = c.cpu.mem.perm p
  read : ∀ p n, c.cpu.mem.canRead p n = true → s.mem.canRead p n = true
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (powerEntry base c.cpu).mem.cells p
  frame : ∀ p, ¬(frame c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p

theorem ready_tail {base : Addr} {c : Invocation base} {s t : CPU} (sq : Squared c s t) :
    AtTail c (chosen t) := by
  have step := decide_words t
  refine ⟨?_, step.stack.trans sq.stack, step.savedOutput.trans sq.output, ?_, ?_, ?_, ?_, ?_⟩
  · rw [step.pc, sq.pc, decision_value sq]
    cases accepted c.cpu <;> simp [BitVec.add_assoc]
  · rw [step.memory]; exact sq.candidate
  · rw [step.memory]; exact sq.permission
  · rw [step.memory]; exact sq.read
  · rw [step.memory]; exact sq.saved
  · rw [step.memory]; exact sq.frame

theorem candidate_valid {base : Addr} (c : Invocation base) : (candidateArea c.cpu).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 1008 + 48 ≤ 1216; decide)

theorem candidate_aligned {base : Addr} (c : Invocation base) : (candidateArea c.cpu).base.toNat % 8 = 0 := by
  rw [candidate_address, BitVec.toNat_sub]
  have h := c.stackAligned
  change ((2 ^ 64 - 208 + (c.cpu.reg 2#5).toNat) % 2 ^ 64) % 8 = 0
  omega

theorem copy_memory {base : Addr} {c : Invocation base} {s : CPU} (ready : AtTail c s) :
    (copied s).mem = writeWords s.mem (outputArea c.cpu).base
      (fun i => s.mem.read64 ((candidateArea c.cpu).base + BitVec.ofNat 64 (8 * i))) 6 := by
  rw [(copy_result s).mem, ready.stack, ready.destination]
  apply copied_words_memory 6 _ _ _ (candidate_valid c) c.output.extent
  intro p hit
  exact c.stackOutput p ⟨regionSlice_inside _ _ _ c.frame_valid (by change 1008 + 48 ≤ 1216; decide) p hit.1, hit.2⟩

theorem copy_read {base : Addr} {c : Invocation base} {s : CPU} (ready : AtTail c s) (p : Addr) (n : Nat)
    (allowed : s.mem.canRead p n = true) : (copied s).mem.canRead p n = true := by
  rw [copy_memory ready]
  exact writeWords_canRead _ _ _ _ _ _ allowed

end Crypto.BlsFpSqrt.RISCV64.Standard
