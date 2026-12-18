import Proofs.BlsHashToG2Point.RISCVChecked

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_final_fetch)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def statusOffset (second : Bool) : Nat := if second then 152 else 138

theorem status_checked (second : Bool) : checkFragment (statusOffset second) (rootCheck second) = true := by
  exact Wrapper.branch_checked second

theorem status_replay {base : Addr} (second : Bool) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (statusOffset second))
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s) :
    Replay base s [[Access.fetch (base + BitVec.ofNat 64 (statusOffset second)) 2]]
      (execute (rootCheck second) s) := by
  have path := fragment_replay (status_checked second) pc image entry (root_data _ _)
  have trace : observations (rootCheck second) s = [[Access.fetch s.pc 2]] := by
    rw [root_shape]; rfl
  rw [trace, pc] at path
  exact path


def destination (second ok : Bool) : Nat :=
  if ok then statusOffset second + 2 else 210

theorem branch_position {base : Addr} {s t : CPU} {second ok : Bool}
    (h : StatusRouted second s t)
    (pc : s.pc = base + BitVec.ofNat 64 (statusOffset second))
    (status : s.reg 10#5 = if ok then 0#64 else 10#64) :
    t.pc = base + BitVec.ofNat 64 (destination second ok) := by
  rw [h.pc, pc, rootAdvance, status, BitVec.add_assoc]
  cases second <;> cases ok <;> rfl

#print axioms status_checked
#print axioms status_replay
#print axioms branch_position

end Crypto.BlsHashToG2Point.RISCV64.Stages
