import Proofs.BlsMillerAdd.RISCVKept
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4200000

namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.BlsMiller (Layout)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsG2Double.RISCV64 (loop)
open Crypto.BlsG2Add.RISCV64 (aesOps loop_keeps_reg execute_keeps_reg)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

theorem stage_result {base : Addr} {l : Layout} {s : CPU}
    (v : l.Valid) (add : l.addition = true) (p : Pointers l s)
    (pc : s.pc = base + 216#64)
    (pool : Pool (afterQ s).mem (l.work + 192#64) (constant base)) :
    Transfers l s.mem (afterQ s).mem (afterOne (afterQ s)).mem (stagedState s).mem ∧
    Pointers l (stagedState s) ∧ (stagedState s).pc = base + 286#64 := by
  obtain ⟨q,d1,k1⟩ := q_effect v add p pc
  obtain ⟨z,d2,k2⟩ := one_effect k1 d1 pool
  have mid : Pointers l (afterOne (afterQ s)) :=
    keep_pointers (t := afterOne (afterQ s)) p fun r h => (stage_registers s r h).2.1
  obtain ⟨t,k3⟩ := t_effect v mid k2 d2
  exact ⟨⟨q,z,t⟩,keep_pointers (t := stagedState s) p (fun r h => (stage_registers s r h).2.2),k3⟩

theorem sum_prepared {base : Addr} {entry s : CPU}
    (v : (locations entry).Valid) (p : Pointers (locations entry) s)
    (pc : s.pc = base + 216#64)
    (pool : Pool (afterQ s).mem ((locations entry).work + 192#64) (constant base)) :
    let t := sumEntry (stagedState s)
    let l := locations entry
    Staged l s.mem t.mem ∧ t.pc = base + BitVec.ofInt 64 Image.riscvG2AddDelta ∧
    t.reg 1 = base + 298#64 ∧ (∀ a, ¬(l.bank .work).Contains a → t.mem.cells a = s.mem.cells a) := by
  obtain ⟨tx,regs,next⟩ := stage_result v rfl p pc pool
  obtain ⟨target,link,_,_,_,mem,_⟩ := sum_entry base _ entry regs next
  dsimp only
  rw [mem]
  exact ⟨tx.staged v rfl,target,link,tx.frame v rfl⟩

#print axioms stage_result
#print axioms sum_prepared

end Crypto.BlsMillerAdd.RISCV64
