import Proofs.BlsMillerDouble.RISCVCode
import Proofs.BlsMillerDouble.Segments
import Proofs.BlsG2Double.RISCVLoops
import Proofs.BlsG2Double.RISCVEntry

set_option autoImplicit false
set_option maxRecDepth 23000
namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute scalar)
open Crypto.BlsG2Double.RISCV64 (testArgs testCycle loop complete_scan scan_loop)
open Crypto.BlsMiller (Layout Inputs)
open Crypto.BlsFp6Neg (readFp2)

def tested (s : CPU) := loop testCycle 12 (execute testArgs s)

private theorem init (s : CPU) :
    (execute testArgs s).reg 7#5 = 12#64 ∧ (execute testArgs s).reg 5#5 = 0#64 ∧
    (execute testArgs s).reg 29#5 = s.reg 18#5 + 192#64 ∧ (execute testArgs s).mem = s.mem := by
  simp only [testArgs, execute, List.foldl_cons, List.foldl_nil, BlsG2Double.RISCV64.scalar_addi]
  simp [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]

theorem test_value (s : CPU) {l : Layout} (p : Pointers l s)
    {m : Arm64.Memory} (h : Inputs l m)
    (z : readFp2 s.mem (l.t + 192#64) = readFp2 m (l.t + 192#64)) :
    ((tested s).reg 5#5 == 0#64) = infinity l m := by
  have flag := complete_scan (execute testArgs s) (init s).1 (init s).2.1
  have source : (execute testArgs s).reg 29#5 = l.t + 192#64 := by rw [← p.point]; exact (init s).2.2.1
  rw [tested, flag, source, (init s).2.2.2, z]
  exact h.infinity.symm

theorem test_frame (s : CPU) : (tested s).mem = s.mem ∧ (tested s).pc = s.pc + 24#64 := by
  obtain ⟨done, pc⟩ := scan_loop (execute testArgs s) (init s).1 12 (by decide)
  refine ⟨done.memory.trans (init s).2.2.2, ?_⟩
  rw [tested, pc, if_pos rfl]
  have first : (execute testArgs s).pc = s.pc + 8#64 := by
    change s.pc + 4#64 + 2#64 + 2#64 = _
    simp [BitVec.add_assoc]
  rw [first, BitVec.add_assoc]
  rfl

theorem skip_effect (s : CPU) :
    (skip.step s).pc = (if s.reg 5#5 = 0#64 then s.pc + 248#64 else s.pc + 4#64) ∧
    (skip.step s).mem = s.mem := by
  simp (config := {decide := true}) [skip, scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken]
  rw [show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]
  split <;> exact ⟨rfl, rfl⟩

theorem route (s : CPU) {l : Layout} (p : Pointers l s) {m : Arm64.Memory} (h : Inputs l m)
    (z : readFp2 s.mem (l.t + 192#64) = readFp2 m (l.t + 192#64))
    {base : Addr} (pc : s.pc = base + 240#64) :
    let t := skip.step (tested s)
    t.pc = base + (if infinity l m then 512#64 else 268#64) ∧ t.mem = s.mem := by
  obtain ⟨same, cursor⟩ := test_frame s
  have flag := test_value s p h z
  refine ⟨?_, (skip_effect _).2.trans same⟩
  rw [(skip_effect _).1, cursor, pc, ← flag]
  simp [BitVec.add_assoc]
  split <;> rfl

#print axioms test_value
#print axioms test_frame
#print axioms skip_effect
#print axioms route

end Crypto.BlsMillerDouble.RISCV64
