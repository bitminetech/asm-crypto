import Proofs.BlsG1Double.RISCVReturn
import Proofs.BlsG2Mul.RISCVStandardReturnEffect
import Proofs.BlsG2Mul.RISCVStandardCapturePath

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Reg)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_index)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_slot caller_return_stack caller_return_pc caller_return_memory frameSlotAddress savedOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X25519.Invert.RISCV64 (execute)

def savedArea (s : CPU) : Crypto.Baseline.Region := ⟨s.reg 2#5 - 112#64, 112⟩

attribute [local irreducible] Crypto.BlsG2MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute

set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

theorem release_facts (entry s : CPU) (valid : (savedArea entry).Valid)
    (sp : s.reg 2#5 = entry.reg 2#5 - 688#64)
    (aligned : (entry.reg 1#5).toNat % 2 = 0)
    (saved : ∀ p, (savedArea entry).Contains p →
      s.mem.cells p = (writeWords entry.mem (entry.reg 2#5-112#64)
        (fun i => entry.reg (frameSlot i).register) 13).cells p) :
    ReturnFacts entry (execute release s) ∧ (execute release s).mem = s.mem := by
  have start : s.reg 2#5 + 576#64 = (savedArea entry).base := by
    rw [sp]
    change entry.reg 2#5 - 688#64 + 576#64 = entry.reg 2#5 - 112#64
    bv_omega
  have read (i : Fin 13) : s.mem.read64 ((savedArea entry).base + BitVec.ofNat 64 (8 * i.val)) =
      entry.reg (frameSlot i.val).register := by
    have equal : s.mem.read64 ((savedArea entry).base+BitVec.ofNat 64 (8 * i.val)) =
        (writeWords entry.mem (entry.reg 2#5-112#64)
          (fun i => entry.reg (frameSlot i).register) 13).read64
          ((savedArea entry).base+BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro (j : Fin 8)
      apply saved
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ valid _ (by
        change 8 * i.val + j.val < 112
        have := i.isLt
        have := j.isLt
        omega)
    rw [equal]
    have base : (savedArea entry).base = entry.reg 2#5-112#64 := rfl
    rw [base]
    exact writeWords_word _ _ _ 13 _ i.isLt (by decide)

  let actual := execute release s
  let old := Crypto.Poly1305.RISCV64.execute (callerLeave 576) s
  obtain ⟨regs, mem, pc⟩ := release_matches s
  have reg (r : Reg) : actual.reg r = old.reg r := by unfold CPU.reg; rw [regs]
  change ReturnFacts entry actual ∧ actual.mem = s.mem
  refine ⟨⟨?_, ?_, ?_⟩, mem.trans (caller_return_memory _ _)⟩
  · rw [pc, caller_return_pc]
    change s.mem.read64 (s.reg 2#5+576#64) &&& ~~~1#64 = entry.reg 1#5
    rw [start]
    have link := read ⟨0, by decide⟩
    change s.mem.read64 ((savedArea entry).base+0#64) = entry.reg 1#5 at link
    rw [BitVec.add_zero] at link
    rw [link]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ aligned
  · rw [reg, show old = Crypto.Poly1305.RISCV64.execute (callerLeave 576) s from rfl, caller_return_stack, sp]
    change entry.reg 2#5-688#64+688#64 = entry.reg 2#5
    exact BitVec.sub_add_cancel _ _
  · intro i
    have inFrame : frameSlot i.val ∈ frameSlots :=
      (show ∀ j : Fin 13, frameSlot j.val ∈ frameSlots by decide +kernel) i
    rw [reg, show old = Crypto.Poly1305.RISCV64.execute (callerLeave 576) s from rfl,
      caller_return_slot _ _ _ inFrame, frameSlotAddress, savedOffset, frameSlot_index,
      BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [start]
    exact read i

#print axioms release_facts
end Crypto.BlsG2Mul.Standard.RISCV64
