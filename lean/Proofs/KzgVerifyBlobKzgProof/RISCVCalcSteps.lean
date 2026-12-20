import Proofs.KzgVerifyBlobKzgProof.RISCVCalcOps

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



def arranged (c : Calculation) (s : CPU) : CPU := match c with
  | .challenge =>
    let a := ((s.put 13 (s.reg 24 + 288)).put 10 (s.reg 18)).put 11 (s.reg 19)
    let b := ((a.put 5 139264).put 5 138240).put 12 (s.reg 23 + 138240)
    let d := (b.put 5 131072).put 5 131240
    (d.advance 32).write (s.mem.write64 (s.reg 23 + 138240) 131240)
  | .evaluate =>
    let a := ((s.put 13 (s.reg 24 + 320)).put 11 (s.reg 23)).put 10 (s.reg 24 + 288)
    let b := ((a.put 5 139264).put 5 138240).put 12 (s.reg 23 + 138240)
    ((b.put 14 393216).advance 28).write (s.mem.write64 (s.reg 23 + 138240) 393216)

theorem calc_effect (c : Calculation) (s : CPU) : execute (calcOps c) s = arranged c s := by
  cases c <;> simp (config := {decide := true}) [execute,calcOps,arranged,add,mov,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step]
  all_goals simp [CPU.reg,CPU.put,CPU.advance,CPU.write,Crypto.RISCV64.Width.store,BitVec.add_assoc]

#print axioms calc_effect

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Wrapper.Follow
