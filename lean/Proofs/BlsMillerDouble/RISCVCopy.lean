import Proofs.BlsMillerDouble.RISCVCopyStep
import Proofs.BlsMillerDouble.CopyZ
import Proofs.BlsG2Add.RISCVFillNative

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.BlsMiller (Layout)
open Crypto.BlsMiller.RISCV64 (Cycle)
open Crypto.RISCV64 (CPU reg_put reg_advance pc_put pc_advance memory_advance memory_put)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.BlsG2Double.RISCV64 (loop)
open Crypto.RISCV64 (Reg Addr reg_zero)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsG2Add.RISCV64 (loop_keeps_reg)

private theorem scalar_addi (s : CPU) (d x : Reg) (imm : Addr) (width : Nat) :
    (scalar (.addi d x imm) width).step s =
      (s.advance width).put d (s.reg x + imm) := rfl

def copiedZ (s : CPU) := loop copyCycle 12 (execute copyArgs s)

theorem copy_setup {l : Layout} {s : CPU} (p : Pointers l s) :
    let t := execute copyArgs s
    t.reg transfer.src = l.work + 672#64 ∧ t.reg transfer.dst = l.t + 192#64 ∧
    t.reg transfer.count = 12#64 ∧ t.mem = s.mem ∧ t.pc = s.pc + 10#64 ∧ t.reg 2 = s.reg 2 := by
  simp only [copyArgs, execute, List.foldl_cons, List.foldl_nil, scalar_addi]
  simp [transfer, reg_put, reg_advance, pc_put, pc_advance, memory_advance, memory_put,
    BitVec.add_assoc]
  exact ⟨p.work, p.point⟩

theorem copy_effect_z {l : Layout} {s : CPU} (v : l.Valid) (dbl : l.addition = false)
    (p : Pointers l s) :
    Finish l false s.mem (copiedZ s).mem ∧ (copiedZ s).pc = s.pc + 28#64 ∧
    (copiedZ s).reg 2 = s.reg 2 := by
  obtain ⟨source, target, sep⟩ := copy_regions v dbl
  obtain ⟨a,b,count,mem,pc,sp⟩ := copy_setup p
  have h := Cycle.progress transfer_correct _ 12 (by decide) (by decide) count
    (by rw [a]; exact source) (by rw [b]; exact target) (by rw [a,b]; exact sep) 12 (by decide)
  have memory := h.memory
  rw [mem,a,b] at memory
  refine ⟨copy_finish v memory, ?_, ?_⟩
  · exact h.pc.trans (by rw [if_pos rfl, pc, BitVec.add_assoc]; rfl)
  · exact (loop_keeps_reg _ copyCycle 2 (by decide +kernel) 12).trans sp

#print axioms copy_setup
#print axioms copy_effect_z

end Crypto.BlsMillerDouble.RISCV64
