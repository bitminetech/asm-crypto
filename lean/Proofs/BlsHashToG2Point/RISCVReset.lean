import Proofs.BlsHashToG2Point.RISCVStep

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)

def reset (s : CPU) := (s.advance 2).put 10#5 0#64
def resetEvents (base _top : BitVec 64) := [[Access.fetch (base + 208#64) 2]]

variable {l : Layout} {base top : BitVec 64} {sc : BorrowScope} {a s t u v : CPU} {i : Phase} {e f : List (List Access)} {active : 0 < i.remaining} {b : CPU}

theorem reset_replay (g : Supply l base top sc a) (h : Cursor l base top a .success s) :
    Path l base top sc s (resetEvents base top) (reset s) := by
  have x := g.ready h.frame
  have pc : s.pc = base + 208#64 := h.pc
  apply Path.wrapper x

  have data : DataGrants [statusOp] s := by apply DataGrants.no_memory; decide +kernel
  have run := fragment_replay Wrapper.status_checked pc x.loaded x.code data
  have trace : observations [statusOp] s = [[Access.fetch s.pc 2]] := rfl
  rw [trace,pc] at run
  unfold reset
  rw [← status_effect]
  exact run

#print axioms reset_replay

end Crypto.BlsHashToG2Point.RISCV64.Stages
