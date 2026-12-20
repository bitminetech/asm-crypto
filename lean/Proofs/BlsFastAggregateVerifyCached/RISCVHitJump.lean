import Proofs.BlsFastAggregateVerifyCached.RISCVReport

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFastAggregateVerifyCached.Image
def skipToAdd := insn (.jump 86) 2

theorem skip_checked : checkFragment 264 [skipToAdd] = true := by decide +kernel

theorem skip_replay {base : Addr} (s : CPU)
    (pc : s.pc = base + 264#64)
    (image : CodeLoadedAt base s) (code : CodeGrants riscvInstructions base s) :
    Replay base s [[Access.fetch (base+264#64) 2]] {s with pc := base+350#64} := by
  have data : DataGrants [skipToAdd] s := by apply DataGrants.no_memory; decide +kernel
  have run := fragment_replay skip_checked pc image code data
  have trace : observations [skipToAdd] s = [[Access.fetch s.pc 2]] := rfl
  have step : skipToAdd.step s = {s with pc := base+350#64} := by
    change {s with pc := s.pc + 86#64} = _
    rw [pc,BitVec.add_assoc]
    rfl
  rw [trace,pc] at run
  rw [← step]
  exact run

#print axioms skip_checked
#print axioms skip_replay

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
