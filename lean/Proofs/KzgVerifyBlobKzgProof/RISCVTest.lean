import Proofs.KzgVerifyBlobKzgProof.RISCVMoves
import Proofs.KzgVerifyBlobKzgProof.RISCVDispatch

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift)
open Crypto.Poly1305.RISCV64 (CodeGrants Op execute observations)
open Crypto.KzgVerifyBlobKzgProof.Image

open Crypto.BlsXmd.RISCV64 (ld li)

def failurePC : Phase → Nat
  | .commitment => 256
  | .parse => 194
  | .proof => 288
  | .verify => 192

def testOps (c : Phase) : List Op :=
  [ins (.branch .ne 10 0 (BitVec.ofNat 64 (failurePC c - returnPC c))) 2]

theorem test_checked (c : Phase) (check : c ≠ .verify) :
    checkFragment (returnPC c) ((testOps c).map Crypto.AES128CTR.RISCV64.Op.core) = true := by
  cases c <;> first | contradiction | decide +kernel

def tested (c : Phase) (s : CPU) :=
  {s with pc := s.pc + if s.reg 10 = 0 then 2#64 else BitVec.ofNat 64 (failurePC c - returnPC c)}

theorem test_effect (c : Phase) (s : CPU) : execute (testOps c) s = tested c s := by
  by_cases h : s.regs[10] = 0#64
  all_goals simp (config := {decide := true}) [execute,testOps,tested,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.RISCV64.Branch.taken,CPU.reg,CPU.advance,h]

def testLog (s : CPU) : List (List Access) := [[.fetch s.pc 2]]

theorem test_linked {base : Addr} (c : Phase) (s : CPU)
    (localTest : c ≠ .verify) (pc : s.pc = base + BitVec.ofNat 64 (returnPC c)) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s) :
    Replay base s (testLog s) (tested c s) := by
  let ops := (testOps c).map Crypto.AES128CTR.RISCV64.Op.core
  have trace : Crypto.AES128CTR.RISCV64.observations ops s = testLog s := rfl
  have data : Crypto.AES128CTR.RISCV64.DataGrants ops s := by
    apply data_from_rows
    intro row here a hit
    rw [trace,testLog,List.mem_singleton] at here
    subst row
    simp at hit
  have path := fragment_replay (test_checked c localTest) pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded ops s = tested c s := by
    change Crypto.BlsFp2Sgn0.RISCV64.execute ((testOps c).map Crypto.AES128CTR.RISCV64.Op.core) s = _
    rw [Crypto.BlsFp2Sgn0.RISCV64.lift_execute,test_effect]
  rw [exec,trace] at path
  exact path

#print axioms test_checked
#print axioms test_effect
#print axioms test_linked

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Wrapper
