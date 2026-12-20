import Proofs.KzgVerifyCellKzgProofBatch.X86Code
import Proofs.KzgVerifyCellKzgProofBatch.Capacity
import Proofs.ChaCha20.X86XorControl
import Proofs.BlsFp2Neg.X86Entry

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg below)
open Crypto.KzgVerifyCellKzgProofBatch.Image (x86Instructions x86ADXInstructions)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.BatchResult (required)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

def loadSize : Instr := ⟨.mov .q (.reg .r10) (.mem (fromReg .r15 0)), 3⟩
def scale : Instr := ⟨.shift .shr .q (.reg .r10) (.imm8 13), 4⟩
def amount : Instr := ⟨.lea .q .r11 (fromReg .rax 256), 7⟩
def compareSize : Instr := ⟨.bin .cmp .q (.reg .r10) (.reg .r11), 3⟩
def capacityBranch : Instr := ⟨.jcc .b 2278, 6⟩

def guardOps := [loadSize, scale, amount, compareSize, capacityBranch]

theorem guard_image :
    ((x86Instructions.drop 15).take 5).mapM decodeChunk = some guardOps ∧
    ((x86ADXInstructions.drop 15).take 5).mapM decodeChunk = some guardOps := by decide +kernel

def capacity (s : Cpu) := s.mem.readSize .q (s.regs.get .r15)

theorem compare_size (s : Cpu) (live : s.ms = none) :
    step compareSize s =
      {s with flags := Flags.sub .q (s.regs.get .r10) (s.regs.get .r11) s.flags, rip := s.rip + 3#64} := by
  simp [compareSize, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Value.trunc_q, Cpu.setFlags, Cpu.setRip]

theorem guard_effect (s : Cpu) (live : s.ms = none) (fits : CountFits (s.regs.get .rax))
    (target : canonical (s.rip + 2301#64) = true) :
    let t := execute guardOps s
    t.rip = s.rip + (if (capacity s).toNat < required (s.regs.get .rax).toNat then 2301#64 else 23#64) ∧
    t.mem = s.mem ∧ t.ms = none := by
  have test := capacity_test (capacity s) (s.regs.get .rax) fits
  simp only [guardOps, execute, List.foldl_cons, List.foldl_nil]
  rw [loadSize, step_mov_reg_mem _ _ _ live rfl, scale, step_shift_reg_nonzero .shr .q _ _
    (by exact live) (by decide), amount, lea_reg _ _ _ _ _ (by exact live), compare_size _ (by exact live),
    capacityBranch, step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc]; exact target)]
  simp only [← test]
  simp (config := {decide := true}) [capacity, live, Value.uval, Value.trunc_q, Value.writeView_q,
    Cpu.getReg,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, Flags.shiftCount, Ea.addr, Ea.offset, fromReg]
  split <;> rfl

#print axioms guard_image
#print axioms guard_effect

end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64
