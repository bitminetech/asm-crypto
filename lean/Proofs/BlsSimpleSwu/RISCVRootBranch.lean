import Proofs.BlsSimpleSwu.RISCVRoot

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {base : Addr} {s : CPU} {second : Bool}

def nextRoot (second success : Bool) : Nat := if success then 308 else if second then 430 else 280

theorem root_branch (c : Invocation base) (cur : LocalState base c.cpu s ((rootSite second).offset + 4))
    (success : Bool) (status : s.reg 10#5 = if success then 0#64 else 10#64) :
    let out := execute (rootCheck second) s
    Path c.cpu s [[Access.fetch (base + BitVec.ofNat 64 (statusOffset second)) 2]] out ∧
      LocalState base c.cpu out (nextRoot second success) ∧ out.mem = s.mem := by
  let out := execute (rootCheck second) s
  have h := route_status second s
  have pos : (rootSite second).offset + 4 = statusOffset second := by cases second <;> rfl
  have pc := cur.cursor.pc
  rw [pos] at pc
  have path := status_replay second s pc (cur.context.wrapper (c := c)) (cur.context.executable (c := c))
  have branch : out.pc = base + BitVec.ofNat 64 (nextRoot second success) := by
    rw [show out.pc = _ from h.pc,pc,status,BitVec.add_assoc]
    cases success <;> cases second <;> rfl
  refine ⟨wrapper_path c path cur.context,cur.advance (c := c) ?_ path.permissions path.read ?_,h.memory⟩
  · exact ⟨branch,(h.regs _).trans cur.cursor.stack,(h.regs _).trans cur.cursor.outputPointer,
      (h.regs _).trans cur.cursor.inputPointer,(h.regs _).trans cur.cursor.table⟩
  · intro p _; rw [h.memory]

#print axioms root_branch

end Crypto.BlsSimpleSwu.RISCV64
