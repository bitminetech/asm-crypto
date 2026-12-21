import Proofs.KzgRecoverCellsAndKzgProofs.RISCVWordOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4300000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.WordLoop
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Access Instruction Branch Width)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins lift add)

def tick (s : CPU) := execute iteration s

theorem effect (s : CPU) :
    let t := tick s
    Transform.Keep s t ∧ (t.reg 25 = s.reg 25 ∧ t.reg 26 = s.reg 26 ∧ t.reg 27 = s.reg 27 ∧ t.reg 8 = s.reg 8) ∧
    t.mem = s.mem.write64 (s.reg 13) (s.mem.read64 (s.reg 14)) ∧
    t.reg 14 = s.reg 14 + 8#64 ∧ t.reg 13 = s.reg 13 + 8#64 ∧
    t.reg 15 = s.reg 15 - 8#64 ∧
    t.pc = if s.reg 15 - 8#64 = 0#64 then s.pc + 16#64 else s.pc := by
  by_cases endAt : s.regs[15] + 18446744073709551608#64 = 0#64
  all_goals simp (config := {decide := true}) [tick,iteration,execute,add,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Branch.taken,CPU.reg,CPU.put,CPU.write,Width.store,Width.load,
    CPU.advance,Transform.Keep,BitVec.add_assoc,BitVec.sub_eq_add_neg,endAt]

theorem same_trace (s t : CPU) (pc : s.pc = t.pc)
    (src : s.reg 14 = t.reg 14) (dst : s.reg 13 = t.reg 13) :
    observations iteration s = observations iteration t := by
  simp (config := {decide := true}) [iteration,observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,ins,lift,add,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,
    CPU.write,Width.store,BitVec.add_assoc,pc]
  exact ⟨src,dst⟩

#print axioms effect
#print axioms same_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.WordLoop
