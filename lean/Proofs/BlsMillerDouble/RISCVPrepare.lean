import Proofs.BlsMillerDouble.RISCVArguments
import Proofs.BlsMillerDouble.RISCVGeometry

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 2400000
namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.BlsMiller (Stage Layout Operands Ports)
open Crypto.RISCV64 (CPU Addr)

/-- Compute the call and return PCs from the checked fragment, while
    discharging the slot bounds and destination separation at this site. -/
theorem prepare_call (base : Addr) (cpu : CPU) (s : Stage) (off site : Nat)
    {l : Layout} (kind : l.addition = false) (v : l.Valid)
    (ok : schedule.grant off s site = true)
    (ptrs : Pointers l cpu) (pc : cpu.pc = base + BitVec.ofNat 64 off)
    (operands : Operands l s cpu.mem) :
    let t := entered s site cpu
    Ports l s ∧ Prepared l s cpu (prepared s cpu) ∧
      (prepared s cpu).pc = base + BitVec.ofNat 64 site ∧
      t.pc = base + BitVec.ofInt 64 (delta s.op) ∧
      t.reg 1 = base + BitVec.ofNat 64 (site + 4) ∧ t.mem = cpu.mem := by
  simp only [schedule, Bool.and_eq_true, beq_iff_eq] at ok
  have pair := ok.1.1
  have address : off + argumentBytes s = site := pair.2
  have ports := s.ports (l := l) (by rw [kind]; exact pair.1) v operands
  have args := argument_effect s cpu ptrs
  have here : (prepared s cpu).pc = base + BitVec.ofNat 64 site := by
    rw [args.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, address]
  obtain ⟨target, back, same⟩ := call_effect base s site cpu here
  exact ⟨ports, args, here, target, back, same.trans args.memory⟩

#print axioms prepare_call

end Crypto.BlsMillerDouble.RISCV64
