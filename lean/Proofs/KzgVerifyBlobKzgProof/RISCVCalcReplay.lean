import Proofs.KzgVerifyBlobKzgProof.RISCVCalcOps
import Proofs.KzgVerifyBlobKzgProof.RISCVCalcSteps

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Wrapper.Follow

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift)
open Crypto.Poly1305.RISCV64 (CodeGrants Op execute observations)
open Crypto.KzgVerifyBlobKzgProof.Image

open Crypto.BlsXmd.RISCV64 (ld li)

open Crypto.BlsXmd.RISCV64 (add)



def calcLog (c : Calculation) (s : CPU) : List (List Access) := match c with
  | .challenge => [[.fetch s.pc 4],
      [.fetch (s.pc+4) 2],
      [.fetch (s.pc+6) 2],
      [.fetch (s.pc+8) 4],
      [.fetch (s.pc+12) 4],
      [.fetch (s.pc+16) 4],
      [.fetch (s.pc+20) 4],
      [.fetch (s.pc+24) 4],
      [.fetch (s.pc+28) 4,.write (s.reg 23 + 138240#64) .double]]
  | .evaluate => [[.fetch s.pc 4],
      [.fetch (s.pc+4) 2],
      [.fetch (s.pc+6) 4],
      [.fetch (s.pc+10) 4],
      [.fetch (s.pc+14) 4],
      [.fetch (s.pc+18) 4],
      [.fetch (s.pc+22) 4],
      [.fetch (s.pc+26) 2,.write (s.reg 23 + 138240#64) .double]]

theorem calc_events (c : Calculation) (s : CPU) :
    observations (calcOps c) s = calcLog c s := by
  cases c <;> simp (config := {decide := true}) [observations,calcOps,calcLog,add,mov,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]


theorem calc_linked {base : Addr} (c : Calculation) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (argPC c)) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s)
    (write : (Access.write (s.reg 23 + 138240#64) .double).permitted s.mem = true) :
    Replay base s (calcLog c s) (arranged c s) := by
  let ops := (calcOps c).map Crypto.AES128CTR.RISCV64.Op.core
  have trace : Crypto.AES128CTR.RISCV64.observations ops s = calcLog c s := by
    rw [← calc_events c]
    cases c <;> rfl
  have data : Crypto.AES128CTR.RISCV64.DataGrants ops s := by
    cases c <;> simp (config := {decide := true}) [ops,calcOps,add,mov,ins,lift,
      Crypto.AES128CTR.RISCV64.DataGrants,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.step,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step,CPU.reg,CPU.put,CPU.advance]
    all_goals exact write
  have path := fragment_replay (calc_checked c) pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded ops s = arranged c s := by
    change Crypto.BlsFp2Sgn0.RISCV64.execute ((calcOps c).map Crypto.AES128CTR.RISCV64.Op.core) s = _
    rw [Crypto.BlsFp2Sgn0.RISCV64.lift_execute,calc_effect]
  rw [exec,trace] at path
  exact path

#print axioms calc_events
#print axioms calc_linked

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Wrapper.Follow
