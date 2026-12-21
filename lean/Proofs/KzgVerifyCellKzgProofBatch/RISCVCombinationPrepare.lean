import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.Poly1305.RISCV64 (execute_append)

def args (k : Linear) (s : CPU) := execute (code k) s

def before (k : Linear) (s : CPU) :=
  match k with
  | .proofs => execute initial s
  | _ => s

theorem split (k : Linear) (s : CPU) : args k s = execute (fetch k) (before k s) := by
  cases k <;> simp only [args,code,execute_append,before] <;> rfl

theorem before_sp (k : Linear) (s : CPU) : (before k s).reg 2 = s.reg 2 := by
  cases k
  · exact (initial_effect s).2.1
  all_goals rfl

theorem before_pc (k : Linear) (s : CPU) :
    (before k s).pc = s.pc + (match k with | .proofs => 16#64 | _ => 0#64) := by
  cases k
  · exact (initial_effect s).1
  all_goals simp [before]

theorem effect (k : Linear) (s : CPU) :
    let u := before k s
    let t := args k s
    Arrays.Keep u t ∧ t.pc = u.pc + bytes k ∧ t.reg 10 = points u k ∧
    t.reg 11 = scalars u k ∧ t.reg 12 = countPtr u k ∧ t.reg 13 = u.reg 18 ∧
    t.reg 14 = dest u k ∧ t.mem = u.mem.write64 (u.reg 18) (u.reg 20) := by
  rw [split]
  exact fetched _ _

#print axioms split
#print axioms before_sp
#print axioms before_pc
#print axioms effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
